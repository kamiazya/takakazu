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
| F | fit, plan, asks, values | range list (4) × domain list (4) × need accuracy (4) × contract accuracy (4) × `need.sites` (4) × site (2) × proof (2) × evidence level (2) × label (2) × completeness of the range form (2) | 32,768 |
| I | pairs of offers | (model (4) × site (2) × label (2)) for each of two offers | 256 |
| S | `selectWith` | lists of length 0 to 3 over 4 keys, with repetition (1 + 4 + 16 + 64 = 85) × tie rule (2) × subject order (2) | 340 |
| G | collect, feasible selection, generation | offer list (7) × further requirements (4) × entry claim equal to the link's id (2) × claim serving the link (2) × claim serving the entry (2) × claim serving the further requirement (2) × site of the offers (2) × profile (2) | 1,792 |
| **Total** | | | **35,156** |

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
  forms (`rangeOf`, `domainOf`) are sound for every list.
- Accuracies, on each side: `exact`, `within 0`, `within 1`, `within 2`.
- `need.sites`: none, `{rust}`, `{wgsl}`, both.
- Site: `rust`, `wgsl`.
- Proof: present, absent.
- Evidence level of the request: `proven`, `tested` (no further requirement).
- Label: `a`, `b`.
- Completeness of the range form: none, given (`rangeOf … cmp`: every word inside the range list
  is an input of the need, which holds by `needOf`'s definition). With it, a domain narrower than
  the range (for example `[0,9]` in `[0,65535]`, witness 15) is SPEC.md's cell H4, the positive
  control P3 (section 6.3). Added in this revision, so that P3 has a cell (rule 8.1-1).

**Group I.** Models: `direct` (`directLowering`), `split` (`splitLowering`), `fixed`
(`fixedLowering`), and `narrow` (`narrowImpl`, a different implementation term whose lowered
model is `direct`'s: the structurally equal duplicate). Sites `rust`, `wgsl`; labels `a`, `b`.

**Group S.** Keys: the `CandidateId`s of the four models of group I in Rust (the fourth equals the
first, so a list with both has one key twice). Each candidate has, for its model index `i`, the
subject `subject-<i>` (subject order 0) or `subject-<3 - i>` (subject order 1, the names reversed),
the values `[(maxError, 0)]` and no claim; profile `[]`. The two orders give, whichever of
`direct` and `split` is the least key, a cell where the name order prefers the other one (the
positive control P6, section 6.3). Added in this revision. Quality requirement: no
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
axis indices in the order above (group F: the completeness last; group S: the tie rule, the
subject order, the list length, then the keys).

**Output** (the printer and the reference): one JSON object per line, one line per input line,
in the same order, in the schema of trial 4's `compare.py` (`tools/compare.py`, a byte copy of
`ef8c9b6`:`research/realization-offer-trial/compare.py`). The six keys that identify a cell are
`"mode"`: the group letter, `"list"`: the axis indices of the input line as a JSON array of
numbers, and `"sites"`, `"request"`, `"quality"`, `"claims"`: `null`. Each output is one further
key whose value is a JSON string:

- F: `"fit"`: `fits | unfit R | unknown R`; `"plan"`: `true | false`; `"asks"`:
  `[(claim,status,class,domain),...]`; `"values"`: `[n,...]`. `R` is one of `domain`, `accuracy`,
  `site`. `status` and `domain` are printed by `reprStr`. `"asks"` is `notGenerated` when the offer
  generates no code.
- I: `"idEq"`, `"le12"`, `"le21"`: `true | false`.
- S: `"decision"`: `chosen k m | tieBroken k [ks] | tie [ks] | undetermined [ks] m |
  duplicateKeys [ks] | duplicateSubjects [subjects] | refused`. Keys are printed by model name.
- G: `"collect"`: `collisions [(id,[labels])] | ok [labels]`; `"generate"`: `refused collisions … |
  refused selection <reason> <decision> [dropped] | refused profileUnsupported | chosen <id>
  support [(claim,status,class)] dropped [(id,reason)] merged [labels]`. Ids are printed as
  `direct-here`, `direct-other`, `split-here`. An output mutant prints `not-produced` where its
  output is not produced (`OUTPUT-MUTANTS.md`). F and the reference never print it.
- A drop reason `(id,reason)` is printed in full, in the form the report holds (section 5.4.1,
  point 4, lines 509-516). `reservedClaim <id>`, `unfit R`, `fitUnknown R`, `noFit`,
  `ambiguous <n>`, `siteUnavailable <site>` and `noProof` are printed as they are. In
  `unmetAssurance [(claim,status,subject,domain),...]`, every failing requirement is printed, with
  its subject as reported: `rust: sha256:<hex>` or `wgsl: sha256:<hex>`, where `<hex>` is the
  SHA-256 of exactly the code, or `sha256:<hex>` of another text, or `-` for none. In
  `notGenerated <refusal>`, the refusal is printed as reported. `unmetAssurance` gives the
  requirement as above. `notLowerable sha256:<hex>` gives the reference of the printer's message
  (`Offer.textRef`). The other refusals are printed by `reprStr`.
- JSON strings escape `"`, `\`, newline, tab, carriage return, and other characters below
  U+0020 as `\u00XX`. Nothing else is escaped.

**The reference's interface** (section 4.2, `reference/offer_ref.py`):
`python3 -I reference/offer_ref.py CELLS.tsv > OUT.jsonl`. It reads the input above and writes
the output above. `run.sh run1` calls it this way. The faulty variant of section 6.4, "Wrong
reference", is `reference/offer_ref_faulty.py`, with the same interface. The reference's
self-test (section 6.3, P7) is `python3 -I reference/offer_ref.py --selftest`: it exits 0 only
when the reference reproduces SPEC.md's cells H1 to H16 and H18 to H25 (SPEC.md, section 2), and
non-zero otherwise. How it holds those cells is the reference's own choice. This interface is
fixed in P3, because the preregistration does not name one (a choice, for review).

The subject text is compared by equality only, as a class: `own` (the subject of the offer's own
code at its site), `other`, or `-` (none).

## Sizes against p1c/PROBLEMS.md (DECISIONS.md item 5)

| Kind | Largest here | Largest in PROBLEMS.md | Within |
| --- | --- | --- | --- |
| Grid cells | 35,156 | 100,000 (dummy grids; PROBLEMS.md:62, :82-84) | yes |
| Interval list length | 2 | 8 | yes |
| Interval bounds | 0, 9, 65535, 65536, 4294967295 | the same set | yes |
| Offers in one proposition | 3 | 6 | yes |
| Key list length | 3 | 16 (H), 8 | yes |
| Requirements in one profile | 3 (two asks, one further) | 24 (H), 12 | yes |
| Claims | 3 | 27 (H), 15 | yes |
| Labels; label length | 2 per collision; up to 6 characters | 8 of 16 characters | yes |
| Key length | 25 by reading (below); not measured | 64 | yes, by reading only |
| Subject length | Rust: 70 and 125 by reading (below). WGSL: only `fixedWgsl` exists as a literal at F (59 characters, 65 with `wgsl: `); the WGSL texts of `direct` and `split` exist nowhere at F and were not printed | 512, 1024 (H) | Rust and `fixed`: yes, by reading; **`direct` and `split` in WGSL: unverified** |

**Key length, by reading.** `CandidateId.encode c = siteCode c.site :: Encoding.model
c.impl.model` (`Offer.lean`:321-322). `Encoding.model` is `strings params ++ body`
(`Offer.lean`:107-134). With the one parameter `x`, `strings ["x"]` is `[1, 1, 120]`, and
`.ret e` is `0 ::` the encoding of `e`. Suppose `model_frontend` (`Examples.lean`:167-169) gives
the expression trees of the source text: `x * 7 / 10`, `x / 10 * 7 + x % 10 * 7 / 10`, and
`(x * 45875) >>> 16`. Then the encodings of `e` have 8, 20 and 7 numbers, and the keys have 13
(`direct`, and `narrow`, which uses `directLowering`), 25 (`split`) and 12 (`fixed`) numbers. The
assumption about `model_frontend` was not checked. If it gives other trees, the lengths differ.
The bound 64 leaves a factor of 2.5.

**Subject length, by reading.** `subject site code = siteName site ++ ": " ++ code`. The Rust
literals `directRust` and `splitRust` (`Examples.lean`:209-213) have 64 and 119 characters. That
they equal what F prints for `directAt .rust` and `splitAt .rust` was not checked. Group G also
prints offers at WGSL. Their texts do not occur at F, so their length is not known without
running F's printer.

The two sizes left unverified cannot be read without running F's printer or `model_frontend`,
which P3 may not run. They are to be measured at readiness. If either exceeds the calibrated
size, DECISIONS.md item 5 applies, and the trial is not registered.

**Differences from PROBLEMS.md's minimal reading** (its section 2, "Grid cells"): it took 3
interval lists, but the four relations need 4 (above), so group F had 16,384 cells and not 9,216
before the completeness axis (now 32,768);
and its group G product, 7 × 4 × 2 × 8 × 2 × 2, is 1,792, not the 3,584 it states. Its total
13,226 is therefore not the minimum; the grid here (35,156) is within its largest dummy grid
(100,000) and above its middle one (20,000). The other sizes of the table are unchanged by the
two new axes: the completeness part adds a proof and no interval, and the reversed subjects have
the same length.
