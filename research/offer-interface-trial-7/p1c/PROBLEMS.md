# P1c: the calibration problem list (committed before calibration starts)

This file is the problem list that section 7.2 of `PREREGISTRATION.md` ("The problem list is
committed before P1c", lines 671-675) requires before calibration starts. Nothing was built,
elaborated or run to write it: every size below comes from the preregistration's text and from
read-only `git show` of `main` = `fee578cefa04ec2d875954e787448a3b29d0167f` and
F = `49b2f4250ec34c67722acd4ef473ab8b8286e6da`. **Nothing may be added to this list after P1c
starts** (line 675). A problem that does not elaborate in P1c is recorded as it fails. It is not
replaced or repaired, and the list does not grow.

Citations of the form `PR:<line>` are lines of `research/offer-interface-trial-7/PREREGISTRATION.md`
at the commit that adds this file. Citations of code are `<commit>:<path>:<line>`.

## 1. What calibration may and may not use

- **Allowed inputs** (PR:663-665): standard types (Lean core: `Bool`, `Nat`, `Int`, `String`,
  `List`, `Option`, products, small `inductive` types written in the calibration files), and
  declarations of `main` that are not named in sections 2 or 5 of the preregistration.
- **Main declarations used**, all read at `fee578c`:
  - from `std/Evident/Verification/Assurance.lean`, whose blob `00c1a8a9…` is the same at
    `main` and F (PR:229): `Assurance.Status`, `Assurance.Interval`, `Interval.sub`,
    `Assurance.Domain`, `Domain.sub`, `Domain.same`, `Assurance.Claim`, `Assurance.Requirement`,
    `Assurance.Profile`, `Requirement.Satisfied`, `Requirement.holds`, `Assurance.failing`,
    `Assurance.check`, `Assurance.Verdict`;
  - from `Evidentc/Realization/Examples.lean` at `main` (the fixtures; that file is changed by F,
    and only `main`'s version is imported): `Examples.directRust` (:212), `Examples.splitRust`
    (:215-216), `Examples.fixedWgsl` (:219), `Examples.inputs` (:222), `Examples.provenAbout`
    (:226-228), `Examples.claims` (:233-236);
  - from `Evidentc/Realization/Plan.lean` at `main`: `subject` and `siteName` (:159-165), and the
    type `Site`.
  None of these names is in the table of section 2 (PR:155-164) or in section 5 (PR:328-344,
  PR:416-441).
- **Calibration-local definitions.** Where a problem needs a function of the same shape as a
  function of section 2 (an interval check, a key order, a grouping), the calibration file
  defines its own, written from the description in this list over the types above. No text of F
  is copied, and no declaration of F is imported. Each such definition is named `Cal.*`.
- **Not used** (PR:668-670): any declaration of F's `Evidentc/` or `std/` that `main` lacks,
  any name of section 2 (also where `main` has a declaration of the same name, such as
  `selectWith` and `applyTie`), any mutant, wrapper copy, negation, selectivity, identity or
  soundness theorem, any `specDef`, the grid at F, and the reference.
- **Where the files are elaborated:** in a scratch worktree of `main` after its build, with
  `lake env lean <file>`. The imports are only `Lean` (for the measuring command of 4.1) and
  `Evidentc.Realization.Examples` (at `main`).

## 2. Lower bounds of the sizes, and how each is derived

| Size | Lower bound | Derivation | Chosen in this list |
| --- | --- | --- | --- |
| Interval list length | 2 | The grid has interval lists of "different lengths" (PR:293-294). A range form has one interval per argument word (F `Range.lean`:67-68, read only for the count). `main`'s three models have one parameter (`main` `Examples.lean`:54-58), so length 1 occurs, and a different length needs at least 2 | 1, 2, 4, 8 |
| Interval bounds | 0 to 4294967295 | `main` `Examples.lean`:234-236 (the claims over `0..613566756`, `0..4294967295`, `0..65535`) | values from {0, 9, 10, 65535, 65536, 613566756, 4294967295} |
| Domain constraints per domain | 1 (2 for "different lengths") | `Examples.inputs` has one constraint (`main` `Examples.lean`:222). The same "different lengths" rule as above | 1, 2, 4 |
| Accuracy pairs | 16 | `exact` and `within t`, `t ∈ {0,1,2}`, on each side (PR:294-295): 4 × 4 | 16 (exhaustive) |
| Three-way decision inputs | 8 | cover, accuracy and site each decided or not (A1, A2 at PR:330-331) | 8 (exhaustive over `Bool`³) |
| Requirement list (profile) length | 3 | The asks are two requirements (F `Offer.lean`:459). The grid's further requirements are none or one (PR:300-301). O7's input needs a non-empty list of further requirements (PR:482-485). So 2 + 1 | 1, 3, 6, 12, and 24 in H |
| Claim list length | 3 serving, plus non-serving claims | Claims serve or do not serve the code link, the entry's claim and each further requirement (PR:302-303). `main`'s fixture list has 3 (`Examples.lean`:233-236) | profile length + 3, so up to 15, and 27 in H |
| Subject string length | 125 | A subject is `siteName site ++ ": " ++ code` (`main` `Plan.lean`:159-165). The longest code text of `main`'s fixtures is `splitRust` (119 characters, `Examples.lean`:215-216), so `"rust: "` (6) + 119 = 125. A6, A7 and O8′ change exactly this field (PR:335-336, PR:344) | 125, 256, 512, and 1024 in H |
| Offers checked in one proposition | 3 | Offer lists of length 0 to 3 (PR:298-299). Each offer is checked on its own profile (PR:418) | 3, 6 |
| Key list length (candidates) | 4 | Candidate lists of length 0 to 3 (PR:297-298), and 3 distinct models plus one structurally equal duplicate (PR:297). A11 is at a two-key list (PR:340), and A12 at a list with one key twice (PR:341) | 2, 4, 8 |
| Key length (numbers in one key) | 25 (hand estimate) | A key is the site code, then the model's encoding (F `Offer.lean`:321-322 and :133-134, read only for the size). By hand from the source text of `main`'s `splitImpl` (`Examples.lean`:56): parameters `[1, 1, 120]` (3), body `0 ::` an expression of 20 numbers (21), site 1: **25**. This is an estimate from the text. It was not evaluated, and the lowered model may differ | 32, 64 |
| Key entries | up to 4294967295 | A literal is encoded as `v.toNat` of a 32-bit word (F `Offer.lean`:110) | values ≤ 4294967295, including 45875 and 65536 |
| Labels per collision; label length | 2 labels; short text | One `CandidateId` twice (PR:299-300). Labels are free text | 2, 4, 8 labels of 16 characters |
| Grid cells | 13,226 (minimal reading) | See below | dummy grids of 1; 1,000; 20,000; 100,000 cells |

**Grid cells, minimal reading of section 4.3** (PR:293-311). The grid is not fixed until P3,
so this is a lower bound from the text. It takes the product of the listed axes within each part,
the smallest set that the words allow where a set's size is not stated, and the sum over the
parts:

- fit, plan, asks and values: interval lists R = 3 (the fewest that give equal, nested, disjoint
  and different lengths), so R² = 9 range-domain pairs; × 16 accuracy pairs × 4 subsets of
  `need.sites` × 2 sites × 2 (entry with or without a proof) × 2 evidence levels × 2 labels
  = **9,216**;
- pairs of offers (`CandidateId` equality and order both ways): (4 models × 2 sites × 2 labels)²
  = **256**;
- `selectWith` lists: lists of length 0 to 3 over 4 keys, 1 + 4 + 16 + 64 = 85, × 2 tie rules
  = **170**;
- collect, feasible selection and generation: 7 offer lists (one each of lengths 0 to 3 with
  distinct ids, one id twice differing in a domain, one id twice differing in a label, one exact
  duplicate) × 4 further-requirement cases × 2 (entry claim equal to the code link's id or not)
  × 8 (claims serving or not serving link, entry, further) × 2 sites × 2 profiles = **3,584**.

The sum is 13,226. The dummy grids of section 5 go above it (20,000) and well above it (100,000),
so that the per-cell rate of the harness is measured on both sides of the bound. A grid fixed
in P3 with more than 100,000 cells is not covered by this calibration (point 5 of section 9).

## 3. The problems

Form `decide` means that the closing tactic is `decide`, after a fixed skeleton where the
statement is a negation (`intro h`, instantiation at the stated literals, `exact absurd … (by
decide)`), as in trial 6's `NK1_T4a` (`8c213a9`:`research/selection-own-properties-trial-6/
confirmation/lean/MaxRec.lean`). Form `simp only [L]` means `simp only` with exactly the lemmas
L, followed by `decide` where it says so. Each problem is an `example`, so nothing enters the
environment. Literals are written out in the file, and none is computed by the elaborator before
the problem.

### Group R: intervals, domains and three-way decisions (shape of A1 to A3 and the cover soundness rows)

| Id | Form | Statement and types | Sizes | Count |
| --- | --- | --- | --- | --- |
| R1 | `decide` | `Cal.sub r d = true` and `Cal.sub r d' = false`, where `Cal.sub : List Assurance.Interval → List Assurance.Interval → Bool` is `r.length == d.length && (r.zip d).all (fun p => p.1.sub p.2)` (main's `Interval.sub`). For each length n, three relations: equal (`r = d`), nested (each interval of `r` strictly inside `d`'s), and disjoint (the last interval disjoint). The false case uses a list of length n+1 for the "different lengths" case | n ∈ {1, 2, 4, 8}; bounds from section 2 | 4 × 3 = 12 |
| R2 | `decide` | `Assurance.Domain.sub d e = true`, `Assurance.Domain.same d d' = false`, over domains of 1, 2 or 4 constraints with variables `"x"`, `"y"`, `"z"`, `"w"` | constraints ∈ {1, 2, 4}; 2 statements each | 6 |
| R3 | `decide` | `Cal.decide : Bool → Bool → Bool → Cal.Decision` (with `inductive Cal.Reason | domain | accuracy | site` and `inductive Cal.Decision | fits | unknown (r : Cal.Reason) | unfit (r : Cal.Reason)`, both `deriving DecidableEq`). It returns `fits` when all three hold, else the first failing in the order domain, accuracy, site. Problems: `∀ a b s : Bool, (Cal.decide a b s = .fits) = (a && b && s)` (true), and `¬ ∀ a b s : Bool, Cal.decide' a b s = Cal.decide a b s` for a copy `Cal.decide'` with `accuracy` in place of `domain` in one arm | 8 cells | 2 |
| R4 | `decide` | `inductive Cal.Acc | exact | within (t : Nat)`, `Cal.Acc.le`. Problems: `∀ a ∈ accs, ∀ b ∈ accs, Cal.Acc.le a b = Cal.bound a ≤ Cal.bound b` over the explicit list `accs = [.exact, .within 0, .within 1, .within 2]` (true), and the negation for a copy whose `bound .exact = 1` (shape of A8) | 16 pairs | 2 |

### Group A: requirements and claims (shape of A5 to A7, O6, O7, O8′ and their soundness rows)

All requirements are `Assurance.Requirement` with `claim`, `required`, `subject := some s` and
`domain := some (Examples.inputs lo hi)`. All claims are made by `Examples.provenAbout`, or are
equal to it with `status := .tested`. A subject of length 125 is `subject .rust Examples.splitRust`.
Longer subjects (256, 512, 1024) are `subject .rust (Examples.splitRust ++ P)`, where `P` is a
literal of the missing length made of the repeated text `"// pad\n"`, cut to the length. The
claim ids are `"code-link-cal"`, `"entry-cal-<i>"` and `"further-cal-<i>"`. No id is F's
`codeLinkClaim`.

| Id | Form | Statement | Sizes | Count |
| --- | --- | --- | --- | --- |
| A1 | `decide` | `Assurance.check cs p = .met`: each requirement of `p` served by one claim of `cs`, and 3 more claims that serve none (another id, the other site's subject, another domain) | profile n ∈ {1, 3, 6, 12} × subject L ∈ {125, 256, 512}; claims n + 3 | 12 |
| A2 | `decide` | `Assurance.check cs p ≠ .met`: as A1, but the claim of the last requirement is about the WGSL subject (`subject .wgsl …`, the change of A6 and O8′) | as A1 | 12 |
| A3 | `decide` | `Assurance.Requirement.Satisfied cs r` for one requirement, with `cs = Examples.claims` extended by the serving claim. This is trial 6's failing shape (`8c213a9`:`…/confirmation/lean/Calibrate.lean`, which needed `maxRecDepth` above 512) | L ∈ {125, 256, 512}; claims 4 | 3 |
| A4 | `decide` | `(offers.all fun p => Assurance.check cs p == .met) = true` for k profiles of 3 requirements each, over one claim list that serves all of them | k ∈ {3, 6}; L ∈ {125, 512}; claims 3k + 3 | 4 |
| A5 | `decide` | `[r₁, r₂] ≠ [r₁', r₂]` where `r₁'` differs from `r₁` only in the subject's site (`"rust: "` against `"wgsl: "`, shape of A6 and O8′), and `[r₁, r₂] ≠ [r₁'', r₂]` where `r₁''` differs only in `required` (`.proven` against `.tested`, shape of A7) | L ∈ {125, 512} | 4 |
| A6 | `decide` | `p ++ q ≠ q ++ p` (the order of the asks and the further requirements, shape of O7), with `p` of 2 requirements and `q` of m | m ∈ {1, 4}; L = 125 | 2 |
| A7 | `decide` | `[r₂] ≠ [r₁, r₂]` (one ask dropped, shape of A5 and O6) | L ∈ {125, 512} | 2 |

### Group S: `simp only` problems (shape of the soundness rows)

| Id | Form | Statement | Sizes | Count |
| --- | --- | --- | --- | --- |
| S1 | `simp only [Assurance.failing, List.filter_append]` | `∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b` | general | 1 |
| S2 | `simp only [List.map_map, List.map_append]` | `∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f)` | general | 1 |
| S3 | `simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]`, then `decide` | the statement of A1 | n ∈ {3, 12}; L = 125 | 2 |
| S4 | `simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]`, then `decide` | the statement of A4 | k = 3; L = 125 | 1 |

### Group K: keys and their order (shape of A9 to A12)

Keys are `List Nat`. Each key list has keys of equal length that share all but their last
number (the worst case for a lexicographic comparison). `inductive Cal.Site | a | b` with
`deriving DecidableEq`.

| Id | Form | Statement | Sizes | Count |
| --- | --- | --- | --- | --- |
| K1 | `decide` | `Cal.least ks = some k`, where `Cal.lex : List Nat → List Nat → Bool` is the lexicographic order (a proper prefix first) and `Cal.least` is `match ks with | [] => none | a :: l => some (l.foldl (fun x y => if Cal.lex x y then x else y) a)` | keys ∈ {2, 4, 8} × length ∈ {32, 64} | 6 |
| K2 | `decide` | `Cal.least' ks ≠ some k` for the copy with `then y else x` (shape of A11) | as K1 | 6 |
| K3 | `decide` | `ks.Nodup` (`List.Nodup`, decided by its instance) and `¬ ks'.Nodup` with one key twice (shape of A12) | keys ∈ {4, 8} × length ∈ {32, 64} × 2 | 8 |
| K4 | `decide` | `¬ Function.Injective (fun s : Cal.Site => (0 : Nat))`, by `intro h` and `exact absurd (h (a₁ := .a) (a₂ := .b) rfl) (by decide)` (shape of A9) | 2 points | 1 |
| K5 | `decide` | `¬ Function.Injective (fun p : Cal.Site × List Nat => p.2)` at the two sites of one key, closed as K4 (shape of A10) | key length 64 | 1 |
| K6 | `decide` | `Cal.encode .a k ≠ Cal.encode .b k`, `Cal.encode s k = (match s with | .a => 0 | .b => 1) :: k` | key length 64 | 1 |

### Group G: collisions and labels (shape of the collect and generation rows)

An offer is `(key, label) : List Nat × String`. Keys have length 32 and labels have 16 characters.

| Id | Form | Statement | Sizes | Count |
| --- | --- | --- | --- | --- |
| G1 | `decide` | `Cal.collisions os = expected`, where `Cal.collisions` lists each key that occurs more than once with the labels of all its offers, sorted by `Cal.sortStr` (insertion sort on `String` by `decide (a < b)`), the keys sorted by `Cal.lex`. There are two lists, one with a key twice differing in label and one with an exact duplicate | offers ∈ {3, 6} × 2 | 4 |
| G2 | `decide` | `Cal.sortStr ls = expected` | labels ∈ {2, 4, 8} | 3 |
| G3 | `decide` | `Cal.collisions os = Cal.collisions os.reverse` | offers ∈ {3, 6} | 2 |

### Group H: scale probes (above every lower bound, to see how the need grows)

| Id | Form | Statement | Sizes | Count |
| --- | --- | --- | --- | --- |
| H1 | `decide` | as A1 | n = 24; L = 1024; claims 27 | 1 |
| H2 | `decide` | as K1 | keys 16; length 128 | 1 |

**Number of problems: 100** (R 22, A 39, S 5, K 23, G 9, H 2). The largest sizes are interval
lists of 8, domains of 4 constraints, profiles of 24 requirements with 27 claims, subjects of
1024 characters, 6 offers in one proposition, key lists of 16 keys of 128 numbers, and dummy grids
of 100,000 cells. Without H, the largest are profiles of 12 requirements with 15 claims, subjects
of 512 characters, and key lists of 8 keys of 64 numbers.

## 4. How each problem is measured

1. **Heartbeats.** A calibration-local command `#cal <id> in <command>` (written in
   `p1c/lean/CalMeta.lean`, Lean core only) reads `IO.getNumHeartbeats` and `IO.monoNanosNow`
   before and after `elabCommand`, and prints `<id> heartbeats=<n> ms=<t> ok=<bool>`. The
   heartbeats include the kernel check of the `example`. Each problem is run once this way, under
   `maxRecDepth 262144` and `maxHeartbeats 0` (no limit).
2. **Recursion depth.** No counter exists, so each problem is also run under each `maxRecDepth`
   of the ladder 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, with
   `maxHeartbeats 0`. The need is the smallest ladder value at which it elaborates, and every
   larger value is checked to pass as well. A problem that fails at 262144, or fails at any
   level for a reason other than the patterns "maximum recursion depth has been reached" and
   "deep recursion detected", is recorded as such (section 6).
3. **Wall time** of each file, by `/usr/bin/time -v` (elapsed, maximum resident set size).
4. The output of each file is kept as written, with its SHA-256.

## 5. Builds, the dry run, the self-tests and sampling

### 5.1 Builds (PR:659-662): `main` and F, unmutated, warm and cold

Each build runs in its own scratch worktree under `TRIAL_TMPDIR`, one at a time, under
`LEAN_NUM_THREADS=1`, `LC_ALL=C`, and memory ≤ 8 GiB.

| Id | What | Timed |
| --- | --- | --- |
| BM-cold | `main`: `lake build` (the default target `Evidentc`; the lakefile is the same at `main` and F) after removing `.lake/build` and `std/.lake/build` | wall time, maximum RSS, free disk before and after |
| BM-warm | `main`: `lake build` again, nothing changed | the same |
| BF-cold | F: as BM-cold | the same. A failure is recorded and published, and the trial is unregistrable until the maintainer decides (PR:661-663) |
| BF-warm | F: as BM-warm. This is the "warm build time of F unmutated" of PR:651-652 | the same |
| BF-part-X | F, sources unchanged: the build outputs (`.olean`, `.ilean`, `.c`, trace and hash files under `.lake/build`) of module X and of every module of `Evidentc` that imports X transitively are removed, then `lake build` runs. X ∈ {`Range`, `Offer`, `Select`, `Feasible`}, the files of the targets of section 5.1 (PR:320-325). Dependents are listed by trial 4's `tools/imports.py`. This measures the rebuild that a mutant of that file causes | the same, per X |

`tests/library/check.sh` is not run in P1c (see point 3 of section 9).

### 5.2 `run.sh` end to end, with a dummy grid and a dummy printer (PR:666)

A harness skeleton `p1c/dry/run.sh` with the run-time features of section 9 (PR:812-814): it sets
`TRIAL_TMPDIR`, the cache variables, `LC_ALL=C` and `LEAN_NUM_THREADS=1` itself. It refuses a
caller's `GIT_*`, `LAKE_*` and `ELAN_*` variables (I7, PR:694-695). It is started with
`setsid nohup`, detached from any tool's time limit. It writes each line to its log with
`stdbuf -oL` and samples free disk at each step. Each step has a wall limit (`timeout`). The
steps:

1. **dummy printer**: `lake env lean --run p1c/dry/Dummy.lean N` in `main`'s worktree. It imports
   only `Init` and reads no declaration of F (or of `Evidentc`). It prints N lines, one JSON
   object per cell in the six-key schema of trial 4's `compare.py` (`mode`, `list`, `sites`,
   `request`, `quality`, `claims`, plus one field `out`), with `out` a fixed function of the cell
   number. N ∈ {1; 1,000; 20,000; 100,000};
2. **dummy reference**: `python3 -I p1c/dry/dummy_ref.py N`, which prints the same lines;
3. `compare.py` on the two outputs (expected: 0 differences). Then on a copy with one cell's `out`
   changed (expected: exactly that cell reported, exit 1);
4. **wall-limit check**: a step `sleep` longer than its limit (limit 5 s, sleep 30 s). It is
   expected to be stopped and logged as a time-limit stop;
5. **disk-floor check**: the disk check called with a floor of free space plus 1 MB. It is
   expected to stop with the floor message. The real floor is 350 MB (PR:804-806);
6. a final summary line, and the SHA-256 of the log.

Timed: each step's wall time, and the per-cell rate of steps 1 to 3 at each N.

### 5.3 The self-tests of section 7.1 (PR:630-640)

| Tool | Source | Self-test in P1c |
| --- | --- | --- |
| Tool E | trial 4: `research/realization-offer-trial/oracle/stmtdiff/StmtDiff.lean` and `selftest.sh`, at `ef8c9b6` (the last commit of that directory; the files were added in `c82823c`). Expected file of trial 5: `research/realization-offer-trial-2/expected/stmtdiff_selftest.diff` at `92b53fd` (SHA-256 `c3327b81…`, trial 5's `PREREGISTRATION.md`:165-205) | `bash selftest.sh <main> <main+scratch> <expected> Evidentc.Realization.Select`, as in trial 6's `check.sh`:283-305 at `8c213a9`. The scratch change is the line `    (ks : List Candidate) : (selectWith p q ks).profile = some p := by`, which is at `fee578c`:`Evidentc/Realization/Select.lean`:1340 (checked read-only). This needs a build of `main` with a scratch change (point 1 of section 9) |
| ES | trial 6: `research/selection-own-properties-trial-6/tools/errset.py` at `8c213a9`, the correction of trial 6's `PREREGISTRATION.md`:779-800. Expected: `expected/es_selftest.txt` there (4 names) | as trial 6's `check.sh`:329-344: E's `Select.lean` with M6 applied by trial 6's `tools/mutate.py`, then ES on the L6 section of trial 5's `results/5dfdbac+worktree.log` (at `92b53fd`). Text only, no build |
| IS | trial 6: `research/selection-own-properties-trial-6/mains/T6Meta.lean` (`identity`, `runIS`) at `8c213a9`. Specification: trial 6's `PREREGISTRATION.md`:300-321 | its three negative controls, on fixtures that are not rows here (PR:634). Trial 6's controls name E′'s theorems, so they need a port to fixtures over `main` (point 2 of section 9) |
| SC | trial 6: the same `T6Meta.lean` (`constsOf`, `scFlagged`, `pathTo`). Specification: trial 6's `PREREGISTRATION.md`:394-424 | its direct and transitive negative controls, on scratch fixtures (PR:635). Same port as IS |
| `mutate.py` | trial 4: `research/realization-offer-trial/tools/mutate.py` at `ef8c9b6`. Trial 6's copy is at `8c213a9`:`research/selection-own-properties-trial-6/tools/mutate.py` | the test of PR:636 needs the P3 replacement texts and a copy of F. In P1c, only trial 6's own `mutate-selftest` (`check.sh`:346-367: M6, M7, M8, K1, K2, K3 on E′'s `Select.lean`, text only) runs (point 4 of section 9) |
| `compare.py` | trial 4: `research/realization-offer-trial/compare.py` at `ef8c9b6` | `python3 -I compare.py --selftest` (3 cases), and step 3 of 5.2 |
| `twins.py`, `shards.py`, `imports.py` | trial 4: `research/realization-offer-trial/tools/` at `ef8c9b6` | "unchanged" (PR:638): no self-test is listed. In P1c, `shards.py` reads F's `tests/library/axioms/` (2496 entries expected, PR:188), `imports.py` walks F's imports (it feeds BF-part-X), and `twins.py` runs on trial 4's `OfferTrial/` as a smoke test. All three are text only |

Trial 5's tools (`research/realization-offer-trial-2/tools/`, `92b53fd`) and trial 6's
`classify.py`, `identity.py`, `judge.py` and `package.py` (`8c213a9`) are not instruments of
section 7.1 and are not run.

### 5.4 Disk and time sampling

- Free disk: `df -B1M --output=avail <TRIAL_TMPDIR>` and the same for the filesystem of the
  worktree, before and after each build and each file of section 3, and every 30 s during a
  build. A build does not start under 350 MB free (PR:804-806).
- Time: `date -u +%FT%TZ` at each step's start and end, and `/usr/bin/time -v` for each build and
  each Lean file (elapsed, user, system, maximum RSS).
- Memory: a measurement whose maximum RSS exceeds 8 GiB is recorded as over the memory ceiling,
  and its time is not used for an estimate.
- Size of the scratch worktrees and `.lake` directories after each build (`du -sm`).

## 6. What calibration sets, and the stop rule

- **Bounds** (PR:676-678). With "need" the largest value measured over all 100 problems:
  `maxRecDepth` = 4 × the largest ladder need of 4.2. `maxHeartbeats` = ⌈4 × the largest measured
  heartbeats / 1000⌉, in the option's unit of 1000 heartbeats. Each wall-time limit = ⌈4 × the
  largest measured wall time of that kind of step⌉ in whole minutes, for each step kind: a
  mutant build (from BF-part-X), a Lean file, a grid run, a tool run. The 60-minute abort of each
  of Phase M and run 1 (PR:807-809) stays as it is. The factor 4 is fixed and is not revised
  (PR:679-682).
- **A problem that fails at every ladder level**, or fails for another reason, gives no need. The
  record says so. If the bounds cannot be set from the problems as listed, the gap is returned to
  the maintainer (PR:39-41), and no problem is added (PR:675).
- **Estimates** (PR:807-808):
  - Phase M ≈ Σ over the 15 library mutants of BF-part-X of its file (Range: A1-A3; Offer:
    A4-A10, O8′; Select: A11, A12; Feasible: O6, O7), plus 18 wrapper elaborations. Each is
    estimated by the wall time of the largest calibration file (with import), because a wrapper
    elaborates over F and cannot be measured here;
  - run 1 ≈ BM-warm + BF-warm + the self-tests of 5.3 + 2 tool E runs + the trial package
    (estimated, as above, by the largest calibration file times the number of trial files fixed
    in P3) + 19 grid runs (at F and under the 18 output mutants) at the measured per-cell rate
    for the grid size fixed in P3 + the rebuilds of the mutant libraries (Σ BF-part-X as above).
- **Stop rule.** If 1.5 × the estimate is above 60 minutes for Phase M or for run 1, the trial is
  **not registrable** as planned (PR:807-808), and that is returned to the maintainer. A build of
  F that fails makes it unregistrable until the maintainer decides (PR:661-663).
- The calibration record (the outputs, logs and their SHA-256) is committed with P3 and is not a
  result of the trial (PR:683).

## 7. Order

1. this list is committed (before anything below);
2. BM-cold, BM-warm (and the tool E self-test's scratch build, if allowed);
3. the Lean files of section 3 in `main`'s worktree, group by group;
4. BF-cold, BF-warm, BF-part-X for each X;
5. the dry run of 5.2, at each N;
6. the self-tests of 5.3;
7. the record and the values of section 6.

## 8. Not confirmed

- The key length 25 is a hand estimate from the source text, not an evaluated encoding.
- The grid lower bound is a minimal reading of section 4.3. P3's grid may be larger.
- The proxies of section 6 (the largest calibration file for a wrapper or for the trial package)
  are not shown to represent their cost. Section 7.2 says so of the calibration inputs in general
  (PR:679-681).
- Whether the lemma names of group S exist under these names in Lean `v4.36.0` was not checked
  (nothing was elaborated). A missing name fails that problem, as recorded under 4.2.

## 9. Points where the preregistration is ambiguous about calibration

1. **Tool E's self-test needs a build that is neither `main` nor F unmutated.** PR:659 allows
   "builds of `main` and of F unmutated". PR:667 allows "the self-tests of section 7.1", and tool
   E's self-test builds `main` with a scratch change (trial 5 `PREREGISTRATION.md`:202-205).
2. **IS and SC have no fixtures yet.** PR:634-635 require their controls "on fixtures that are
   not rows here". Trial 6's controls name E′'s theorems, and E′ may not be built here. The port
   is trial code, which PR:30 places in P3.
3. **`mutate.py`'s self-test needs P3's texts and a copy of F** (PR:636). PR:668-669 forbid "any
   mutant" in P1c. Applying a text without building may or may not be "running a mutant".
   `check.sh` at F (B2) is not on the allowed list either.
4. **"Fixtures of `main`"** (PR:664-665) does not say whether library functions of `main` (such as
   `Assurance.check`) count. This list uses them where they are unchanged at F and are not in
   section 2.
5. **Sizes fixed later.** The grid (PR:291) and the literals of A6, A7, O7 and O8′ (PR:335-336,
   PR:482-485, PR:494-495) are fixed in P3, after calibration. The preregistration does not say
   what happens when P3 fixes a size above the calibrated one.
6. **Rounding and floors.** PR:676-677 do not say to what unit "rounded up" applies. They also do
   not say whether a calibrated bound may be below Lean's defaults (`maxRecDepth` 512,
   `maxHeartbeats` 200000) or below the placeholders of PR:191. For the B-own rows, a low bound
   turns an overrun into a refutation (PR:401-404).
7. **"Wall limits" against the 60-minute abort.** PR:676 sets wall limits at 4 × the need, and
   PR:808-809 abort each phase at 60 minutes. The step to which each limit applies is not stated.
8. **Partial rebuilds.** Removing build outputs to time a mutant-like rebuild (BF-part-X) is
   read here as a build of F unmutated. PR:651 names only "the warm build time".
9. **Tool E at F.** Tool E's fixed list of 23 constants includes `sortByName` (trial 4
   `StmtDiff.lean`:31-55), which F's `Select.lean` replaced by `sortByKey` (F `Select.lean`:421,
   :756). Tool E would stop at F with a missing constant. This is not a calibration step, but B1
   (PR:581-582) depends on it.
