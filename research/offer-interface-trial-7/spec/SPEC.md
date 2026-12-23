# SPEC.md: behaviour of the rebuilt Offer interface, for trial 7's independent reference

Sources (only these, at commit `d910ecf6e9e1c617027811609321d6432ef59016` of the takakazu
repository):

- `README.md` = `research/integrated-architecture/README.md`
- `IDENTITIES.md` = `research/integrated-architecture/IDENTITIES.md`

Each sentence ends with its citation `[file:line]`. A sentence marked **not stated** records that
the two sources say nothing, or nothing unambiguous, on the point; the reference must not treat
such a point as specified. A sentence marked **reading** records an inference from cited lines
that the sources do not spell out; the reviewer should judge each reading. The grid formats are
those fixed in P3 of the preregistration (section 4.3); this file refers to them and does not
change them.

Revision 1: no statement rests only on the proposed signatures of the rebuild plan (the code
blocks of README.md section 5.2); where only such a block said something, the statement is now
marked "reading" or "not stated", or cites prose lines.

Notation used below (my own, not from the sources): a need has a range (its `space`, with an
interval form), an accuracy and a set of admitted sites; a contract has a domain (with an interval
form) and an accuracy; an offer has a site, a language, a lowered model, a label and a list of
entries, each entry being (contract, fit decision, optional proof).

---

## 1. Behaviour statements

### 1.1 The fit decision

- **B1.** A fit decision has exactly three outcomes: fits, unfit and unknown. [README.md:14-15]
  [README.md:109] [README.md:96]
- **B2.** A fit that cannot be proven is reported as unknown, never as unfit. [README.md:96]
- **B3.** Fitting means three things together: the contract's domain covers the need's range,
  the contract's accuracy implies the need's accuracy, and the need admits the site.
  [README.md:219-220] [IDENTITIES.md:67-68]
- **B4.** The fit is decided logic about the contract and the need; it is not evidence, and it
  does not depend on the environment. [README.md:219-220] [IDENTITIES.md:68-69]
- **B5.** The fit is decided per (contract, site): the site is an argument of the fit, not a field
  of the realization. [README.md:522-523] [README.md:734] [IDENTITIES.md:138-140]
- **B6.** When the need's range has an interval form and the contract's domain has one too, the
  interval forms decide coverage. [README.md:138-139]
- **B7.** If the range's intervals are a sub-domain of the domain's intervals, the cover is
  `covered`. [README.md:580]
- **B8.** The notes give a necessary condition only: the cover can be `notCovered` only if the
  range form carries its optional completeness part and some word inside the range lies outside the
  domain; when that condition fails, the cover is `unknown`. [README.md:583-584]
- **B8a.** Reading: when that condition holds, the cover is `notCovered`; the notes do not state
  this sufficiency. [README.md:583-584] [README.md:790-791]
- **B9.** Without completeness, a cover that fails the interval check therefore yields an unknown
  fit, not an unfit one. [README.md:157] [README.md:790-791]
- **B10.** The decision is `fits` exactly when the cover is `covered`, the accuracy implication
  holds and the site is admitted. [README.md:585-586]
- **B11.** An `unknown` cover, with accuracy and site decided, gives `unknown` with the reason
  `.domain`. [README.md:586-587]
- **B12.** Accuracy and site are booleans, so neither can be undecided. [README.md:587-588]
- **B13.** A `notCovered` cover gives `unfit .domain` (reading: `unfit .domain` is derived only
  when completeness is given, and it is the outcome of a refuted cover). [README.md:790-791]
  [README.md:583-584]
- **B14.** A `within 2` contract does not imply an `exact` need. [IDENTITIES.md:119-120]
- **B15.** Reading: an `exact` contract implies a `within 2` need; the source says that a rule
  based on exact id equality would wrongly stop an `exact` record from being read for a `within 2`
  ask, which presupposes that `exact` implies `within 2`. [IDENTITIES.md:49-50]
- **B16.** Not stated: whether `within s` implies `within t` for `s ≤ t`, and whether an accuracy
  implies itself (reflexivity). [IDENTITIES.md:78] [README.md:225]
- **B17.** Not stated: the names of the reasons for a failed accuracy or a non-admitted site; only
  `.domain` is named in the sources. [README.md:587] [README.md:790-791]
- **B18.** Not stated: which reason is reported when several parts fail at once (for example a
  refuted cover at a non-admitted site). [README.md:585-588]
- **B19.** Ambiguous: when the cover is `unknown` but the site is not admitted (so the fit is in
  fact false), B11 says `unknown .domain` if "decided" means "computed", while B3 and B10 would
  allow `unfit`; the sources do not settle which. [README.md:586-588] [README.md:96]
- **B20.** Not stated: how lists of intervals of different lengths are compared by the sub-domain
  check (per parameter by position, or otherwise); the sources say only that positional comparison
  applies only when both forms share one convention as index, and that ranges name the model's
  parameters. [README.md:861-865]

### 1.2 When a plan exists

- **B21.** An entry has a plan if and only if two things hold: its proof is there, and its decision is `fits`.
  [README.md:619-620]
- **B22.** An entry without a proof (tested-only) never has a plan and never becomes code; it is
  only data for the selection. [README.md:622-624]
- **B23.** Tested evidence yields neither a `Realizes` nor a `Plan`. [README.md:375-377]
  [README.md:623-624]
- **B24.** A plan requires a fit proof; there is no plan without one. [README.md:61]

### 1.3 The requirements an offer asks

- **B25.** The asks come from a single fitting entry, the one in use. [README.md:255-256]
  [IDENTITIES.md:178-179]
- **B26.** The asks always contain the code-to-model link requirement, keyed by the CandidateId,
  at the evidence level of the ask itself. [README.md:625-626] [IDENTITIES.md:110-111]
- **B27.** Hence, even at level `tested`, a record for the link is required. [README.md:626]
  [IDENTITIES.md:111]
- **B28.** The identifier, subject and range of the link requirement are provisional; its claim id
  is **not stated**. [README.md:627]
- **B29.** The other requirement (the entry's claim) equals the plan's claim requirement for that
  entry, with the subject computed from the CandidateId. [README.md:628-629]
- **B30.** Required status: the request's evidence level is asked of the code link and also of the
  claim for the entry that was chosen. [README.md:803-804]
- **B31.** Only `proven` and `tested` can be asked as levels. [README.md:462]
- **B32.** A `proven` request needs both the entry's proof and the link. [README.md:620-621]
  [IDENTITIES.md:194-195]
- **B33.** Subject: the subject text is computed from the site and the printed code, which are
  functions of the CandidateId; nobody writes it. [README.md:211] [IDENTITIES.md:59]
- **B34.** The CandidateId determines the subject, but nothing claims that distinct CandidateIds
  give distinct subjects. [README.md:631-632] [README.md:259-261]
- **B35.** Reading (a chain of inferences): the requirement's range is recomputed from the bounds, and the bounds carry the
  intervals of the request's range form; so the domain of an ask is the requested range, not the
  contract's domain. [README.md:339-341] [README.md:579] [README.md:138]
- **B36.** The entry claim's id: **not stated** where it comes from; the plan keeps a free-text
  claim id as a lookup key for now, and the claim requirement never reads it from the realization.
  [README.md:546-547] [README.md:550-552]
- **B37.** Not stated: whether a tested-only entry (no plan) asks an entry-claim requirement as well
  as the link, since B29 is phrased through the plan; B30 names "the chosen entry's claim" at the
  request's level without restricting it to planned entries. [README.md:628-629] [README.md:803-804]
- **B38.** The values, error bound included, come from the contract of that very entry.
  [README.md:630] [README.md:390-392]
- **B39.** The values give the error bound only. [README.md:853]
- **B40.** Not stated: the numeric error bound for `exact` or `within t`. [README.md:630]

### 1.4 Acceptance of a requirement by records

- **B41.** Write an ask as S (subject), C (contract), D (range), E (conditions), L (level). A record
  supports it only if: the record's subject equals S (or equals ImplId(S), for an
  environment-independent record); its range covers D;
  its contract implies C; its conditions contain E; and its status is L or above.
  [README.md:221-227] [IDENTITIES.md:74-80]
- **B42.** Coverage of ranges is containment of the asked range in the recorded range; a narrower
  record never serves. [IDENTITIES.md:118]
- **B43.** A tested record never meets a proven ask. [README.md:375-376]
- **B44.** Not stated: the full order of statuses; they form a partial order of proven, tested,
  assumed, unknown and refuted. [README.md:299-300]
- **B45.** For the records that share id, subject and range, the weakest of them decides, whatever its
  contract, and a refutation that overlaps blocks on top of that. [README.md:233-236]
  [IDENTITIES.md:86-90]
- **B46.** Equality of ids or of keys, on its own, never admits a claim. [README.md:383-384]
- **B47.** On the product path, acceptance stays with `Assurance.check` until the maintainer
  decides. [README.md:912]

### 1.5 CandidateId and ImplId, and their equality

- **B48.** ImplId is made of the lowered model, compared by structure, together with `m`, `I` and
  `conv`. [README.md:210] [IDENTITIES.md:58]
- **B49.** ImplId excludes the proof, the theorem name, the claim id, the domain, the accuracy, the
  site and the label. [README.md:210] [IDENTITIES.md:58]
- **B50.** CandidateId is ImplId plus the execution site, the output language and the lowering and
  convention. [README.md:211] [IDENTITIES.md:59]
- **B51.** CandidateId excludes the contract, the evidence, the verdict and the label.
  [README.md:211] [IDENTITIES.md:59]
- **B52.** Equality of CandidateIds is decided by the kernel: the site has decidable equality and
  the model is compared by structure. [IDENTITIES.md:59]
- **B53.** Equal models give pointwise equal implementations, so two offers with different `impl`
  terms but equal models have one ImplId. [IDENTITIES.md:58] [README.md:656-658]
- **B54.** Hence two offers that differ only in label, or only in a contract (domain or accuracy),
  or only in proof, have equal CandidateIds (reading from B49 to B51). [README.md:210-211]
- **B55.** Two offers with one model at two different sites have one ImplId and two CandidateIds.
  [README.md:721-722] [README.md:245-246]
- **B56.** Two offers with structurally different models have different ImplIds and different
  CandidateIds (reading from B48 and B50). [README.md:210-211]
- **B57.** In the current step the site is today's `Backend.Target` (Rust or WGSL), and the
  separation of execution site from language is a later Draft. [README.md:496-497]
- **B58.** Not stated: whether, in the current step, an offer whose language differs from its site
  is legal; the legality relation between site and language is proposed for the later step.
  [README.md:133-134] [README.md:174-175]

### 1.6 Ordering of candidates

- **B59.** The tie rule orders candidates by key or by a stated order, and never by the label.
  [README.md:663] [IDENTITIES.md:193]
- **B60.** The selection step adds an explicit key order. [README.md:757]
- **B61.** Not stated: the concrete key order (which CandidateId is smaller), and whether it is
  total or reflexive. [README.md:757] [README.md:663]
- **B62.** Reading: since the label is not in the key, the answer of the order's `le` on two
  candidates does not change when either label changes. [README.md:663] [README.md:211]

### 1.7 Selection and its tie rules

- **B63.** Selection chooses one candidate by a quality requirement, computes every verdict with
  `Assurance.check`, and records the choice; the caller supplies no verdict. [README.md:62]
- **B64.** The decisions of the selection are: chosen, tieBroken, tie, undetermined, duplicate
  names (to become duplicate keys) and duplicate subjects, and refused. [README.md:62]
  [README.md:660-661]
- **B65.** Inside the selection, identity is still the name, which now holds the CandidateId.
  [README.md:129-131] [README.md:113]
- **B66.** A repeated key or a repeated subject refuses the whole selection. [README.md:62]
  [README.md:660-662]
- **B67.** The duplicate-subjects refusal is kept even though subjects are functions of
  CandidateIds. [README.md:259-262] [IDENTITIES.md:185-189]
- **B68.** The selection is order independent (permutation of the candidates). [README.md:62]
  [README.md:452]
- **B69.** The best-first result is optimal only within the list it was given.
  [README.md:460] [README.md:159]
- **B70.** Tie rule `refuse`: the sources mention only that ties may be refused; the decision it
  yields for a tie (reading: `tie`) is **not stated**. [README.md:907] [README.md:62]
- **B71.** Tie rule `leastName`: the sources name it but do not define it; reading: a tie is broken
  in favour of the least name, and since the name holds the CandidateId and ties order by key, the
  least CandidateId wins, with decision `tieBroken`. [README.md:907] [README.md:131]
  [README.md:663] [README.md:62]
- **B72.** Not stated: the decisions for an empty candidate list and for a list where no candidate
  meets the quality requirement. [README.md:62]

### 1.8 Collecting offers

- **B73.** Collect runs before the selection, merges offers with one CandidateId and reports
  contradictory verdicts as collisions. [README.md:129-131]
- **B74.** Offers sharing a CandidateId form a single candidate; their labels, theorems and claim ids
  do not matter. [README.md:216-218] [IDENTITIES.md:64-66]
- **B75.** After collect, each CandidateId appears in a single offer. Entries of offers that share
  an id are concatenated; every entry retains its own contract, fit and proof; labels are retained. [README.md:642-643]
- **B76.** Entries with different contracts are never merged into one verdict. [README.md:644]
  [IDENTITIES.md:213-214]
- **B77.** No input entry is lost: each lies in exactly one result offer. [README.md:645]
- **B78.** Collect reports a collision precisely when one CandidateId and one contract marker carry
  decided verdicts that contradict (`fits` against `unfit`). [README.md:646-647] [IDENTITIES.md:210-212]
- **B79.** `unknown` beside `fits` is not a collision. [README.md:647-648] [IDENTITIES.md:215]
- **B80.** Collect does not depend on input order, up to permutation. [README.md:649]
- **B81.** Changing the domain makes another contract, and a name never merges the two.
  [IDENTITIES.md:219-220]
- **B82.** Different labels merge, and both labels are reported. [IDENTITIES.md:208-209]
- **B83.** Contradiction inside the sources (see section 5): Draft step 6 refuses more widely than
  B78, treating as a collision any entries that differ in claim id, in fit tag, in whether a proof
  is present, or in accuracy,
  until a contract marker exists. [README.md:866-871]
- **B84.** Ambiguous: for an exact duplicate (same CandidateId, identical entries), decision (a)
  says identical entries are merged, while B75 and B77 say entries are concatenated and each input
  entry lies in one result offer; whether the result holds one entry or two is **not stated**.
  [README.md:15] [README.md:642-645]
- **B85.** Not stated: how a contract marker is computed, so whether two entries with different
  domain predicates but one interval form share a marker. [README.md:824-825] [IDENTITIES.md:231-233]
- **B86.** A record whose contract kind is unknown is no collision; it is reported, and an ask that
  reads it is refused. [README.md:651-653] [IDENTITIES.md:60]

### 1.9 Feasible selection

- **B87.** Feasible selection considers just those offers for which `Plan.check` can succeed on
  their plan.
  [README.md:64] [README.md:71-72]
- **B88.** Each offer's asks and further requirements are checked by `Assurance.check` before the
  selection, and the survivors go to the selection under an empty profile. [README.md:872-875]
- **B89.** Further requirements carry an id, subject, range and level, are checked offer by offer
  before the selection, and again by `Plan.check` at generation. [README.md:803-806]
- **B90.** A caller cannot write beforehand a requirement about the chosen code as subject; that
  subject belongs only to the code link of the offer. [README.md:807-809]
- **B91.** Profile: the caller's profile is left out of the generation input until the shared
  policy is decided. [README.md:729-730] [README.md:801-802]
- **B92.** Not stated: what a non-empty caller profile does. [README.md:801-802] [README.md:715]
- **B93.** An offer whose fit is unknown is dropped under a reason of its own (`fitUnknown`); it
  is reported neither as an unfit offer nor as a sign of infeasibility. [README.md:135-136]
  [README.md:156] [README.md:677-678] [README.md:787-788]
- **B94.** An unknown offer is never a candidate. [IDENTITIES.md:191-192]
- **B95.** Missing objective: an objective on a metric other than the error bound (for example an
  operation count) is refused as `missingObjective`. [README.md:853-854]
- **B96.** Reserved code-link claim id: **not stated**; the sources give no reserved id for the
  link (B28) and say nothing of a further requirement, or an entry claim, that uses the link's id.
  [README.md:627]
- **B97.** Related fact: under today's rule a same-id weaker record decides, and the interim rule
  for the issuing path is one id per kind of evidence. [README.md:385-389]
- **B98.** Drop reasons are keyed by CandidateId. [README.md:744]
- **B99.** Ambiguous: for the 1805fe4 Draft an offer at an unavailable site is neither considered
  nor excluded, while the pipeline of the rebuild lists site availability among the feasibility
  checks whose failures are dropped with reasons (reading). [README.md:64] [README.md:110]
- **B100.** Not stated: the drop reason when an offer's own asks or further requirements are not
  met, and the drop reason for a fitting entry without a proof. [README.md:110] [README.md:872-875]
- **B101.** Not stated: which reason applies when the need does not admit the site (an unfit fit,
  or a separate drop for the site); the names of the drop reasons other than `fitUnknown` are not
  given in prose. [README.md:110] [README.md:156] [README.md:219-220]

### 1.10 Generation

- **B102.** Generation is the one entry point and returns code with a record, or a refusal.
  [README.md:65]
- **B103.** A refusal holds no code. [README.md:65]
- **B104.** A collision found by collect gives the refusal `collisions`, and no code.
  [README.md:719]
- **B105.** The pipeline names the refusal's contents as the dropped offers, the selection and a
  search outcome. [README.md:115] Reading: a refusal that is not a collision carries the
  selection's record and the dropped offers. [README.md:115] [README.md:65] A refusal for a
  stopped search, `GenerationRefusal.search`, is proposed separately (C6) and remains a proposal;
  whether the rebuild includes it is **not stated**. [README.md:159] [README.md:148-150]
- **B106.** The record reports the selection by reference and holds subjects by digest only.
  [README.md:452] [README.md:65] [README.md:115] The generation path is recorded, with the stages
  that produced the code. [README.md:288-289] [README.md:720] Reading: the record also holds the
  dropped offers with their reasons and the support (each requirement with the claims that
  support it); the prose names the drop reasons and a checked support but not the record's fields.
  [README.md:110] [README.md:65]
- **B107.** The record holds subjects by digest only, and does not show the text of excluded
  offers. [README.md:65] [README.md:464]
- **B108.** An independent specification (`ServesSpec`) is what the support is checked against. [README.md:65]
  [README.md:341]
- **B109.** The generation result does not depend on input order. [README.md:65] [README.md:714]
- **B110.** When two offers at two sites share one ImplId, a single proof underlies both, yet each
  needs its own link to be proven. [README.md:721-722]
- **B111.** Not stated: the order of the support entries in the record. [README.md:65]
- **B112.** Not stated: a `merged` field of the record; the sources only say that collect merges
  offers and that merged labels are kept and reported. [README.md:129-131] [README.md:643]
  [IDENTITIES.md:209]
- **B113.** Every field of the generation input and both fields of the request take part; no input
  is accepted and then ignored. [README.md:811]

---

## 2. Hand-computed cells for the reference's self-test

Common inputs unless a cell says otherwise (my notation): need range predicate `0 ≤ a ≤ 10` with
range form intervals `R = [0,10]` and no completeness part, need accuracy `within 2`, need sites
`{rust}`; contract domain predicate `0 ≤ a ≤ 10` with domain form `D = [0,10]`, contract accuracy
`exact`; offer site `rust`, language `rust` (site and language always equal, because B58 leaves
other pairs open), model `M1`, label `a`, one entry. "Link" is the code-link
requirement, "EntryReq" the entry-claim requirement.

| Cell | Inputs (changes from common) | Expected output | Statements used |
|---|---|---|---|
| H1 | none | cover `covered`; decision `fits` | B7, B10, B15 |
| H2 | site `wgsl`, language `wgsl` | decision `unfit`, reason: site (constructor name not stated) | B3, B10, B12, B17 |
| H3 | need range predicate `0 ≤ a ≤ 20` with `R = [0,20]`, no completeness | cover `unknown`; decision `unknown .domain` | B8, B9, B11 |
| H4 | need range predicate `0 ≤ a ≤ 20` with `R = [0,20]` and completeness given; contract domain predicate `0 ≤ a ≤ 10` with `D = [0,10]`; witness 15 lies in the range and outside the domain | cover `notCovered`; decision `unfit .domain` (rests on the reading B8a) | B8, B8a, B13 |
| H5 | contract accuracy `within 2`, need accuracy `exact` | decision `unfit` (reason name not stated) | B14, B10, B17 |
| H6 | H1 with proof | plan present | B21 |
| H7 | H1 without proof | plan absent | B21, B22 |
| H8 | H2 with proof | plan absent | B21 |
| H9 | H6, request `proven` | asks contain Link at `proven` and EntryReq at `proven`; EntryReq subject = subject(rust, printed M1 code); EntryReq domain = `R` (reading B35); Link claim id, subject and range not stated | B26, B28, B29, B30, B33, B35 |
| H10 | H7, request `tested` | plan absent; values present (error bound from the `exact` contract, number not stated); asks contain Link at `tested`; EntryReq presence not stated | B22, B27, B37, B38, B40 |
| H11 | two offers, labels `a` and `b`, otherwise equal | CandidateIds equal; `le` both ways gives the same answers as for one offer with itself | B51, B54, B62 |
| H12 | two offers, domains `[0,10]` and `[0,5]`, otherwise equal | CandidateIds equal | B51, B54 |
| H13 | two offers, models `M1` and `M1'` (different `impl` term, structurally equal model) | CandidateIds equal | B53 |
| H14 | two offers, models `M1` and `M2` (structurally different) | CandidateIds different | B56 |
| H15 | two offers, model `M1`, one at site and language `rust`, one at site and language `wgsl` | ImplIds equal; CandidateIds different | B55 |
| H16 | collect `[o1, o2]`: one CandidateId; `o1` label `a`, entry with domain predicate `0 ≤ a ≤ 10` (`D = [0,10]`); `o2` label `b`, entry with domain predicate `0 ≤ a ≤ 12` (`D = [0,12]`); both entries `fits`, same accuracy, both with a proof | ok: one offer holding both entries, each with its own contract, fit and proof; labels `a` and `b` kept; no collision (no contradictory verdicts, whatever the markers; Draft step 6 lists no domain difference) | B75, B76, B78, B81, B82, B83 |
| H18 | collect `[o1, o2]`: one CandidateId, labels `a` and `b`, same contract; `o1`'s entry `fits` with a proof, `o2`'s entry `unknown .domain` without a proof | on the plan's rule: ok, one offer holding both entries; no collision (Draft step 6, README.md:867, would differ on the fit tag; that rule is not used here) | B75, B79 |
| H19 | collect `[]` | ok, empty list | B75 |
| H20 | selection with two candidates with one CandidateId | whole selection refused (duplicate keys) | B66 |
| H21 | generation where collect reports a collision | refusal `collisions`; no code | B103, B104 |
| H22 | generation, single offer of H6, request `proven`, available `[rust]`, claims at hand: a proven claim serving EntryReq and a proven claim serving Link, no further; quality requirement with no hard constraint and one objective on the error bound only | ok; decision `chosen` (reading); chosen = that offer's CandidateId; support covers EntryReq and Link (order not stated); dropped empty (reading B106) | B26, B39, B41, B64, B87, B95, B102, B106, B111 |
| H23 | H22 without the claim serving Link | the offer fails its own asks before selection and is dropped (drop reason not stated); no code; a refusal carrying the dropped offer (reading B105); the decision of the then empty selection is not stated | B26, B72, B88, B100, B103, B105 |
| H24 | generation, single offer of H3 | no code; a refusal (reading B105) whose dropped list is [(its CandidateId, `fitUnknown` with reason `.domain`)]; never reported as unfit | B93, B98, B103, B105 |
| H25 | H22 with a tested claim instead of the proven EntryReq claim | the offer's EntryReq fails; refusal as in H23 | B43, B88 |

### 2.1 Removed from the self-test: H17

A collision needs two entries of one CandidateId with one contract marker, one `fits` and the
other `unfit`; one contract at one site cannot carry both, so the two entries must have different
domain predicates that share a marker. [IDENTITIES.md:210-212] [README.md:646-647] How a marker is
computed is not stated (B85), so the inputs cannot be written from the notes, and H17 is not part
of the self-test or of P7. [README.md:824-825]

---

## 3. Expected answers of the positive controls (preregistration section 6.3)

| Control | Expected answer | Statements |
|---|---|---|
| P1 covered and fitting | cell H1: `fits` | B7, B10, B15 |
| P2 unknown cover | cell H3: `unknown .domain` | B8, B9, B11 |
| P3 refuted cover | cell H4: `unfit .domain` (rests on the reading B8a; inputs as in H4, with the domain predicate `0 ≤ a ≤ 10`) | B8, B8a, B13 |
| P4 plan at Rust, `unfit .site` at WGSL | one offer with need sites `{rust}`, a proof and the covered contract: at site and language `rust` decision `fits` and plan present (H1, H6); the same at site and language `wgsl`: decision `unfit` with the site reason and plan absent (H2, H8). The constructor `.site` is the preregistration's name; the sources name no site reason | B3, B10, B17, B21 |
| P5 tested-only entry | cell H10: no plan; values present; Link present at `tested` | B22, B27, B38 |
| P6 tie by structure | two candidates that tie on the quality requirement, with labels chosen so that the label order prefers the candidate whose CandidateId is greater under the key order: under `leastName` the chosen candidate is the one with the least CandidateId, decision `tieBroken`; under `refuse` no candidate is chosen | B59, B62, B70, B71 |
| P7 self-test | the reference reproduces cells H1 to H16 and H18 to H25 (H17 is not a self-test cell; see section 2.1) | section 2 |

## 4. Not stated (collected)

B8a (reading), B16, B17, B18, B19, B20, B28, B36, B37, B40, B44, B58, B61, B70, B71 (definition of `leastName`),
B72, B84, B85, B92, B96, B99, B100, B101, B105 (`search` refusal), B106 (record fields), B111,
B112.

## 5. Tensions and contradictions between cited lines

1. Collision rule: the plan (B78, B79) against the rule of Draft step 6 (B83).
   [README.md:646-648] [README.md:866-871]
2. Exact duplicate: identical entries merged against entries concatenated (B84).
   [README.md:15] [README.md:642-645]
3. Unknown cover at a non-admitted site: `unknown .domain` against a provable `unfit` (B19).
   [README.md:586-588]
4. Unavailable site: neither considered nor excluded (1805fe4 fact) against a feasibility check in the
   rebuild's pipeline (B99). [README.md:64] [README.md:110]
