# The grid of trial 7 (PREREGISTRATION.md, section 4.3, lines 291-311)

Fixed in P3 (section 0, line 30). The cells are written by `tools/grid.py`; the outputs at F are
printed by `lean/mains/T7GridPrint.lean` with `lean/OfferTrial/T7Grid.lean`; the reference
(written blind, section 4.2) reads the same cell file and prints the same output format. The
printer has not been elaborated or run: section 7.2 forbids running the grid at F before
registration.

## The rule

**A full product of the axes within each of four groups, and the groups one after the other**
(F, I, S, G). Section 4.3 lists its axes by the step they feed; the groups follow those steps.
No axis of section 4.3 is left out. The cell count is the sum over the groups:

| Group | What it feeds | Axes (size) | Cells |
| --- | --- | --- | --- |
| F | fit, plan, asks, values | range list (4) × domain list (4) × need accuracy (4) × contract accuracy (4) × `need.sites` (4) × site (2) × proof (2) × evidence level (2) × label (2) | 16,384 |
| I | pairs of offers | (model (4) × site (2) × label (2)) for each of two offers | 256 |
| S | `selectWith` | lists of length 0 to 3 over 4 keys, with repetition (1 + 4 + 16 + 64 = 85) × tie rule (2) | 170 |
| G | collect, feasible selection, generation | offer list (7) × further requirements (4) × entry claim equal to the link's id (2) × claim serving the link (2) × claim serving the entry (2) × claim serving the further requirement (2) × site of the offers (2) × profile (2) | 1,792 |
| **Total** | | | **18,602** |

`python3 -I tools/grid.py --count` prints these counts.

## The axis sets (index order as in `tools/grid.py`)

**Group F.** Model `scale`, interface `wordInterface`, convention `wordConvention`, implementation
`split` (exact on every word) with `splitLowering`, name `"scale"`.

- Range list and domain list, each from the same four interval lists: `[0,65535]`, `[0,9]`,
  `[65536,4294967295]`, and `[0,65535],[0,65535]` (length 2). Their pairs include an equal pair
  (a list with itself), a nested pair (`[0,9]` in `[0,65535]`), a disjoint pair
  (`[65536,4294967295]` and `[0,65535]`) and pairs of different lengths. Three lists cannot give
  all four (a nested pair and a disjoint pair of the same length need three lists of length 1,
  and the different length needs a fourth). The need's inputs are the words inside the range list
  (`needOf`), and the contract's domain the words inside the domain list (`contractOf`); the
  forms (`rangeOf`, `domainOf`) are sound for every list, and the range form carries no
  completeness part.
- Accuracies, on each side: `exact`, `within 0`, `within 1`, `within 2`.
- `need.sites`: none, `{rust}`, `{wgsl}`, both.
- Site: `rust`, `wgsl`.
- Proof: present, absent.
- Evidence level of the request: `proven`, `tested` (no further requirement).
- Label: `a`, `b`.

**Group I.** Models: `direct` (`directLowering`), `split` (`splitLowering`), `fixed`
(`fixedLowering`), and `narrow` (`narrowImpl`, a different implementation term whose lowered
model is `direct`'s: the structurally equal duplicate). Sites `rust`, `wgsl`; labels `a`, `b`.

**Group S.** Keys: the `CandidateId`s of the four models of group I in Rust (the fourth equals the
first, so a list with both has one key twice). Each candidate has the subject `subject-<i>` for its
model index, the values `[(maxError, 0)]` and no claim; profile `[]`. Quality requirement: no
hard constraint, the objective `errorMetric`, and the tie rule `refuse` or `leastName`.

**Group G.** Need `needSmall`, range `smallRange`, request `proven`, available `[rust, wgsl]`,
name `"scale"`, quality `leastFirst`. For the site `s` of the cell (`s'` the other site):

- Offer lists: `[]`; `[direct@s]`; `[direct@s, split@s]`; `[direct@s, split@s, direct@s']`
  (lengths 0 to 3, distinct `CandidateId`s); `[direct@s, narrow@s]` (one `CandidateId` twice,
  differing in a domain: `[0,9]`, no proof); `[direct@s, copy@s]` (differing in a label);
  `[direct@s, direct@s]` (an exact duplicate).
- Further requirements: none; one satisfied (`further-sat`, when its claim is at hand); one not
  satisfied (`further-uns`, never served); one with the code link's claim id.
- Entry claim of the first offer equal to the code link's id: no, yes.
- Claims at hand: each of a proven claim with the link's id, with the id `direct`, and with the
  id `further-sat`, each about the printed text of `direct` at `s` over `[0,65535]`, present or
  absent.
- Site: `rust`, `wgsl`. Profile: `[]`, or `[direct, proven]`.

## Formats

**Input** (`tools/grid.py OUT`): one line per cell, tab-separated: the group letter, then the
axis indices in the order above (group S: the tie rule, the list length, then the keys).

**Output** (the printer and the reference): the input line, a tab, then the outputs:

- F: `fit=<fits | unfit R | unknown R>;plan=<true|false>;asks=[(claim,status,class,domain),...];values=[n,...]`, with `R` in `domain`, `accuracy`, `site`, `status` and `domain` printed by `reprStr`, and `asks=notGenerated` when the offer generates no code;
- I: `idEq=<bool>;le12=<bool>;le21=<bool>`;
- S: `decision=<chosen k m | tieBroken k [ks] | tie [ks] | undetermined [ks] m | duplicateKeys [ks] | duplicateSubjects n | refused>`, keys by model name;
- G: `collect=<collisions [(id,[labels])] | ok [labels]>;generate=<refused collisions … | refused selection <reason> <decision> [dropped] | refused profileUnsupported | chosen <id> support [(claim,status,class)] dropped [(id,reason)] merged [labels]>`, ids as `direct-here`, `direct-other`, `split-here`.

The subject text is compared by equality only, as a class: `own` (the subject of the offer's own
code at its site), `other`, or `-` (none).

## Sizes against p1c/PROBLEMS.md (DECISIONS.md item 5)

| Kind | Largest here | Largest in PROBLEMS.md | Within |
| --- | --- | --- | --- |
| Grid cells | 18,602 | 100,000 (dummy grids) | yes |
| Interval list length | 2 | 8 | yes |
| Interval bounds | 0, 9, 65535, 65536, 4294967295 | the same set | yes |
| Offers in one proposition | 3 | 6 | yes |
| Key list length | 3 | 16 (H), 8 | yes |
| Requirements in one profile | 3 (two asks, one further) | 24 (H), 12 | yes |
| Claims | 3 | 27 (H), 15 | yes |
| Labels; label length | 2 per collision; up to 6 characters | 8 of 16 characters | yes |
| Key length | not measured (estimate 25 in PROBLEMS.md) | 64 | **unverified** |
| Subject length | not measured: the literals `directRust` and `splitRust` of F's `Examples.lean`:209-213 have 64 and 119 characters, so 70 and 125 with `rust: `; whether they equal what F prints was not checked, and the WGSL texts were not printed | 512, 1024 (H) | **unverified for WGSL** |

Two sizes cannot be read without running F's printer and encoder, which P3 may not run; they are
to be measured at readiness, and if either exceeds the calibrated size, DECISIONS.md item 5
applies (the trial is not registered).

**Differences from PROBLEMS.md's minimal reading** (its section 2, "Grid cells"): it took 3
interval lists, but the four relations need 4 (above), so group F has 16,384 cells and not 9,216;
and its group G product, 7 × 4 × 2 × 8 × 2 × 2, is 1,792, not the 3,584 it states. Its total
13,226 is therefore not the minimum; the grid here (18,602) is within its largest dummy grid.
