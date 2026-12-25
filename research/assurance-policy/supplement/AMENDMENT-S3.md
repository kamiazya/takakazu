## 16. Amendment S3 (2026-12-22, before S, before any run): disk gate by measured sizes, a space watch, and a longer invocation window

Status: **registered text, approved by the maintainer on 2026-12-22 at 12:03 UTC**, written
before S, before any preflight and before any run of this supplement. Its replacement texts
(16.1–16.4) have been applied in place to `AMENDMENT-S2.md`, `AMENDMENT-S2-NOTES.md` and
`PRE-RUN.md` (16.4.8 lists the few further edits made while applying them). Like Amendments S1
and S2, it is part of this preregistration, so its text is in S and hashed in
`supplement/MANIFEST.sha256`. It is to be reviewed independently before S, under 15.14, and
listed in sections 12 and 13 with the outcome; 16.10 lists what that review must still check
before the commit. An independent review and two re-reviews of its draft were made on
2026-12-22; their fixes are in this text.

**Fixed by the approval:** `BUD` = 22,200 s and `DEAD` = `BUD` + 600 s = 22,800 s. **Unchanged:**
the run ceiling `CEIL` = 216,000 s (about 60 h) and every evaluation criterion (16.5). The
formal run stays on hold until an environment of 16.8 exists. No billing, no external
environment, no destructive deletion.

**References inside this section.** `16.n` is a part of this section. The labels A1–A8 (16.1.2),
B1–B8 (16.2.3), L1–L12 (16.6), E6–E8 (15.10, E), `D3.<k>` and `DM` (15.10, D) and A-fast
(16.1.5) are used as defined there. "Section 5", "section 7" and so on, without `16.`, are the
preregistration's.

**Sources.** All line numbers `S2:n`, `NOTES:n` and `PRE:n` refer to the files **before** this
amendment was applied, on the branch of the supplement at `e30d786`, paths relative
to `research/assurance-policy/supplement/`. "S1" is `AMENDMENT-S1.md` (section 14), "S2" is
`AMENDMENT-S2.md` (section 15), "NOTES" is `AMENDMENT-S2-NOTES.md`, "REDUCE" is `REDUCE.md` (the
reduction study), "PRE" is `PRE-RUN.md`, "PREREG" is `PREREGISTRATION.md`.

### 16.0 What this amendment does

**Maintainer's decision (2026-12-22), after the reduction study; approved for registration on
2026-12-22 at 12:03 UTC.**

1. Make REDUCE's candidate **D-1b** the first candidate: the preflight's disk gate D3 is judged
   **build by build, with measured sizes**, instead of once before any build at planned upper
   values (S2:909–923).
2. Include REDUCE's candidate **T-1**: a longer invocation window, by starting every invocation
   detached, outside the experimenter's tool and its two-hour stop of a background task.
3. Keep the evaluation criteria. The formal run stays held until a suitable environment exists.
   No billing, no external environment, no destructive deletion.

**How it is applied.** S2 was itself not yet registered, so the replacement texts of 16.1–16.4
were written **into S2, `PRE-RUN.md` and NOTES in place, before S**, and the record paragraph of
16.4.6 was appended to S2's 15.15. No registered file (PREREG sections 0–13, the registered
`results/`) and no evaluation criterion is edited. This section keeps the replaced and the new
texts side by side, as the record of what changed.

**What it does not change.** No prediction, falsifier, cell, check, must-fail column, stop rule
of section 5, order of section 7, shard list of 14.2, control, row, count, first cell, or
definition of "caught" or "incomplete". No rule of 15.7 other than its constants `BUD` and
`DEAD`. The start rule `e + ⌈1.5 · est_max⌉ ≤ BUD`, the estimates, the labels, the overrun,
signal and stalled-start rules, the induced-end rule, the ceiling `CEIL` = 216,000 s, the
reserve `RES`, the margin rule of S2:703–704, the run's disk checks (S2:723–726) and `ENOSPC` as
a permanent `error` (S2:767–768) all stay. 16.5 proves this condition by condition.

**What it adds to the review list.** One new exception to "nothing loosened" (the budget `BUD`,
16.2), and one change of S2's own preflight gate that can be read as loosening (the staged
gate, 16.1). 16.6 flags every point where a reader could see a loosening.

**What it tightens.** A run shard that may have run short of space is always an `error`, and
never gets the exceptions of 14.4 (S1:162–163), 6.3 or the OOM rule (16.1.5). `B_S` counts
as at least 10 GiB in the run's disk table. These close a hole that already exists in S2 as
written (S2 has no way to tell a lack of space from an ordinary failure), and which smaller
headroom would make real. Wherever the draft offered a choice, the stricter option was taken.

**Naming.** S2's disk item "D4" of 15.10 (the table with measured values) is renamed **`DM`**
here and in every replaced text, because "D4" is also S2's decision on the ceiling (S2:72).

---

### 16.1 Change A (D-1b): the preflight's disk gate, build by build, with measured sizes

#### 16.1.1 The idea, in one paragraph

S2's D3 adds every item that is not yet measured at a planned upper value (20 GiB for `B_T`, and
so on) and refuses to build anything unless about 73 GiB is free (REDUCE 1.1). Those values are
"only a gate before any byte is built" (S2:921–923): the run never uses them, because the run's
checks use the measured table (S2:924–925). Under this change the preflight applies **the
rule of 15.8** before each step that writes, with every item that an earlier step measured at
its **measured** size (the largest over every preflight, 16.1.4), the items **of the step it
admits at S2's planned upper values**, the derived items `G` and `R` at their derived values,
`K` at 64 MiB until it is measured, and only the items of **later** steps at 0. The step is
also bounded by the existing guard (S2:871–872), sampled more often. `DM`, the table with
measured values only, stays the binding gate for S, and becomes an explicit refusal.

#### 16.1.2 Replacement texts

**A1. S2:719–722** (15.8, "When it is checked", item 1). Replace:

> 1. In the preflight, **before any build** (15.10, item D3). Nothing is held yet, so
>    `required(f) = need(f) + margin(f)`.

with:

> 1. In the preflight, **before each step that writes**, as the staged gate `D3.<k>` of 15.10,
>    item D3. Each gate applies the rule above (`held`, `remaining`, `required`, the margin on
>    the total) with the need of each item taken from the gate's row of the table in 15.10,
>    item D3: an item measured by an earlier step at its measured size; **every item that the
>    admitted step writes at its planned upper value of 15.10, item D3**, including its writes
>    under `PREFLIGHT_DIR` (`PRE`) and `Q`; `G` and `R` at their derived values; `K` at 64 MiB
>    until item B5 measures it; and only the items of **later** steps at 0. So each gate asks,
>    for the step it admits, for no less than S2's D3 asked for it; it asks less than S2's D3
>    only for steps that come later, each of which has its own gate before it. A staged gate is
>    not a forecast of the run. The forecast is item `DM`, which has no item at 0 and no planned
>    value, and which is the table the run uses.

**A2. S2:747–750** (15.8, "Shortage", first bullet). Replace:

> - in the preflight, nothing is built. The preflight prints the table below and the shortfall, and
>   exits with status 4;

with:

> - in the preflight, at a gate `D3.<k>` or at `DM`: the step it guards and every later step are
>   not made. The preflight prints the table below and the shortfall, keeps every record made so
>   far (15.9, "Its records"), and exits with status 4. A step stopped during a build by the
>   guard of 15.9 ("Caps") ends the preflight in the same way. A preflight that exits with status
>   4 has no passing `DM` table, so S cannot be made from it;

**A3. S2:767–768** (15.8, "Not covered"). Replace:

> **Not covered.** A child that gets `ENOSPC` during a shard is still an `error` result (14.4, B3).
> The checks above are there so that this does not happen. It is listed for review (15.14).

with:

> **Space during a shard**, fixed now. It replaces "Not covered" and is stricter than it.
>
> - **Watch.** During every shard, the driver samples, every 5 s and for every file system that
>   holds an area, `avail(f)` (`df -B1 --output=avail`) and `iavail(f)`
>   (`df --output=iavail`). It records in the shard's `done` or interruption line the least
>   `avail(f)` and the least `iavail(f)` seen, per file-system label.
> - **Space-suspect shard.** A shard is *space-suspect* if any of these holds:
>   1. a sample had `avail(f) < margin(f)` on any file system;
>   2. a sample had `iavail(f)` below the larger of 100,000 and 1 % of the file system's inodes;
>   3. after the shard, on some file system `f`, the **total** by which the items on `f` hold
>      more than their needs in `DM` (each measured on its own paths, as above) is at least
>      half of `margin(f)`, which shows that the accounting the margin rests on did not hold;
>   4. the standard error of any of its children contains one of the **space strings**:
>      `No space left on device`, `ENOSPC`, `error code: 28`, `Disk quota exceeded`, `EDQUOT`,
>      and every further string that item E8 (15.10) found. Before S, the committed inputs (the
>      mutants, the controls, the harness, the oracle) are searched for the space strings, and
>      the result is recorded in `MEASURED.md`; a match there is a false alarm that can only
>      make a shard `error` (below), and is listed.
>      To search it, the driver also writes each child's standard error to
>      `RUN_DIR/stderr/<shard id>/<child>`, mode 0400, as 15.5 does for results. The driver
>      reads it only to search for the space strings, and records only `space-match yes|no`. No
>      one reads it before `complete`, under the same rule and the same disclosure as result files
>      (15.5, which replaced 14.11, S2:1158). It is kept, never deleted, and, when
>      copied into `supplement/results/` at the end with the rest of `RUN_DIR` (14.1), redacted
>      per 15.9 when copied. Its bytes are
>      part of item `R`, whose bound gains 64 MiB for them; beyond that, condition 3 holds.
> - **A space-suspect shard is always an `error` result** (14.4), whatever its end:
>   - it never gets the exceptions of 14.4 (S1:162–163): neither "the expected non-zero exits of
>     section 6.3" nor "a build that fails in step 3" (recorded as "not elaborated") is
>     recorded with `ok`;
>   - it is never an interruption, an overrun, an `interrupted-oom` retry or a pause, and it is
>     never recomputed;
>   - its `body` records `space-suspect` and which of 1–4 held, and its rows are incomplete
>     with the reason "space".
> - A shard that is not space-suspect is judged by 14.4 and 15.7 as before.
> - A child that gets `ENOSPC` during a shard is an `error` result (14.4, B3), as before. The
>   checks above are there so that this does not happen. The staged gate of 15.10, item D3,
>   acts only in the preflight, before S: in the run, `need(f)` is always `DM`'s measured table,
>   with `B_S` at least 10 GiB, and checks 2 and 3 are as written. It is listed for review
>   (15.14).
>
> A false alarm under 1–4 can only turn an outcome into `error` and its row into
> "incomplete". It can never make a row caught, held, expected or "not elaborated".

**A4. S2:871–875** (15.9, "Caps", third bullet and the paragraph after it). Replace:

> - during each build, `avail(f)` is sampled every 30 s for each file system. If it falls below
>   `margin(f)`, the build is stopped.
>
> A build stopped by a cap is printed as "exceeds `<cap>`". Its time is then known only to exceed
> the cap, and its shard is treated as unrunnable in the projection (item P).

with:

> - during each build, and during the writes of item T5, `avail(f)` is sampled every **5 s** for
>   each file system, by the same sampler that measures `Q`. It also records the largest drop
>   of `avail(f)` between two consecutive samples. When a sample is below the `margin(f)` of
>   the gate `D3.<k>` that admitted the step, the step is sent `SIGTERM` to its process group
>   within 5 s of that sample, then `SIGKILL` after 30 s. Whether a build ran short of space is
>   judged only from these samples and its exit status, never from its messages.
>
> A build stopped by the 4 h cap is printed as "exceeds `<cap>`". Its time is then known only to
> exceed the cap, and its shard is treated as unrunnable in the projection (item P). A step
> stopped by the space guard is printed as "exceeds available space", with the bytes its item
> held at the stop as a lower bound `≥ <bytes>`, and the preflight ends with status 4 (15.8).

**A5. S2:903–925** (15.10, "D. Disk, before any build", items 1–4). Replace the heading and the
four items with:

> **D. Disk, staged: each gate before the step it admits**
>
> 1. For each area of 15.8, and for `PREFLIGHT_DIR` under the label `PRE`: its label, its
>    file-system type, which areas share a file system, and whether `RUN_DIR`'s parent is
>    local. `PRE` is a label of the preflight only and is never an area of the run; its writes
>    (the estimation copy of item B3, the dummy files of items T5 and T6) are counted on its file
>    system at the gate of the step that makes them.
> 2. `avail(f)` for every local file system, before and after each step that writes. A file
>    system that holds no area and grows by more than 64 MiB during a build is printed as
>    `OTHER-n`, with its growth.
> 3. **The staged gates.** Before each step below, `tools/shards.py preflight` applies the rule
>    of 15.8 (`avail(f) ≥ remaining(f) + margin(f)` on every file system, with
>    `margin(f) = max(1 GiB, ⌈0.25 · need(f)⌉)` on the total `need(f)`, S2:703–704, unchanged),
>    using the same code that the driver uses for 15.8's checks 2 and 3. It prints the table of
>    15.8 for the gate, one line per file system, as `D3.<k> <labels> <type> need=<B> held=<B>
>    margin=<B> required=<B> avail=<B> shortfall=<B> pass|short`.
>
>    | Gate | Before | At measured size | At S2's planned upper value (the admitted step) | At derived or fixed value | At 0 (later steps only) |
>    | --- | --- | --- | --- | --- | --- |
>    | `D3.0` | B1, and the start of T6 | — | `B_T` 20 GiB; `Q` 5 GiB | `G` (S2:696–697); `R` (60 MB, 14.8, plus 64 MiB for `stderr/`, A3); `K` 64 MiB; T6's records 1 MiB (`PRE`) | `B_P`, `E`, `B_S`, `C` |
>    | `D3.1` | B2 | `B_T`; `OTHER-n` so far | `B_P` 10 GiB; `E` 1 GiB; `Q` 5 GiB | as `D3.0` | `B_S`, `C` |
>    | `D3.2` | B3's builds (after its hash check, which writes nothing) | `B_T`, `B_P`, `E`; `OTHER-n` so far | the estimation copy under `PRE`, 10 GiB (S2's `B_S`); `Q` 5 GiB | as `D3.0` | `B_S` of the run, `C` |
>    | `D3.3` | B4 | as `D3.2`, and the run's `B_S` at `max(B3's estimate, 10 GiB)` | `C` 10 GiB; `Q` 5 GiB | as `D3.0` | — |
>    | `D3.4` | B5's local clone | every item but `K`; `Q` at its measured peak | `K` 64 MiB | `G`, `R` | — |
>    | gate of T5 | T5, after `DM` | every item | — | T5's writes under `PRE`: `G` (the filled `scratch/`) and the 331 dummy results (bounded by `R`) | — |
>
>    `Q` is counted at 5 GiB for every step that builds, whatever was measured before, since
>    each build writes its own temporary files. With every area on one file system, `D3.0`
>    requires 28,344,682,240 B of need plus the margin of 7,086,170,560 B, that is
>    35,430,852,800 B (about 33.0 GiB), against about 73 GiB under S2. Each later gate requires
>    what its items need and do not yet hold, plus the margin on the total. A step therefore
>    starts only if its own items fit at S2's planned upper values; if one of them is larger
>    still, the guard of 15.9 ("Caps") stops it.
> 4. **`DM`, the binding table** (S2's item "D4", renamed), after B5 and before T5: the table of
>    15.8 with every item at its measured value, with four floors at S2's planned upper values:
>    `B_S` at `max(B3's estimate, 10 GiB)`, `E` at `max(measured, 1 GiB)`, `C` at
>    `max(measured, 10 GiB)` and `K` at `max(measured, 64 MiB)` (these three were measured once
>    each, on one executable, one copy and a young clone); no item at 0, and no planned value
>    other than these floors. Each measured value is the largest
>    over every preflight that measured it (16.1.4). It is the table recorded in `MEASURED.md` and
>    in the manifest, and the one that 15.8's checks 2 and 3 use in the run. If any file system
>    is short, the preflight stops (15.8), prints the shortfall per file system, and exits with
>    status 4.
> 5. **The margin against fast writes.** For each file system, the largest drop of `avail(f)`
>    between two consecutive 5 s samples, over every step of every preflight, is printed as
>    `drop5(f)`, and the largest single file written by any step (an executable, an `.olean`, a
>    temporary file seen by the sampler) as `wmax`. `margin(f)` in `DM` and in the run is the
>    largest of `max(1 GiB, ⌈0.25 · need(f)⌉)` (S2's rule, the floor), `4 · drop5(f)` and
>    `2 · wmax` (a tightening). This bounds how far `avail` can fall between two samples of the
>    run's watch, and the size of one write, relative to the margin (A3, 16.1.5).
>
> The values that S2 gave as "planned upper values" stay, for the step each gate admits. Items
> of later steps are not counted, because each later step has its own gate. No staged gate is a
> forecast: what the run needs is `DM`.

**A6. S2:1003–1004** (15.10, T5, last paragraph). No change; T5 now runs after `DM` and its
own gate (A5, item 3, last row).

**A7. S2:1046–1051** (15.10, P4). No change. `L` stays "not measured" (REDUCE's D-6 is not
adopted).

**A8. S2:788** (15.9, "It may"), after the bullet on dummy shards, add:

> - run `lean`, `lake`, the C compiler and `python3` on dummy files of `shards.py` under
>   `PREFLIGHT_DIR/work/`, writing to `/dev/full`, to record how each reports a full disk
>   (15.10, item E8). No input of the trial is read; item T stays free of Lean.

#### 16.1.3 What is measured, when, and by which committed script

| What | When | How | By |
| --- | --- | --- | --- |
| `avail(f)` | at each gate, and every 5 s during each build and T5's writes | `df -B1 --output=avail` (S2:705–706) | `tools/shards.py preflight` |
| each item's size (`B_T`, `B_P`, `E`, `B_S` per module, `C`) | right after the step that writes it exits, before the next gate | larger of `du -sB1` and `du -sB1 --apparent-size`, on the item's own path (S2:708, 712–714) | same |
| `Q` | throughout B1–B4 | largest use of `TMP` seen by the 5 s sampler | same |
| `K` | in B5 | `du` of a local clone made the way the driver makes it; no push | same |
| `OTHER-n` | before and after each build | D2 | same |
| `DM` | after B5 | the rule of 15.8 with measured values only (largest over every preflight), `B_S` ≥ 10 GiB | same, same code path as the driver's checks 2 and 3 |
| `drop5(f)` | over every step that writes | largest fall of `avail(f)` between two consecutive 5 s samples | same |
| the space strings (fixed and from E8) in the committed inputs | before S | a search of the files of `research/assurance-policy/` (A3, condition 4) | same |

`tools/shards.py` is committed to the branch of S before the preflight starts, and its SHA-256
is printed at the head of the preflight log and recorded in `MEASURED.md`, like every driver file
tested (S2:883–886). If the file differs in S, the tests of item T are repeated on the file of
S (as S2 says), and `DM` is recomputed by the file of S from the recorded sizes; nothing is rebuilt
for that, and the new table replaces the old.

#### 16.1.4 Refusal behaviour, summarized

| Where | Shortage found | Behaviour |
| --- | --- | --- |
| Preflight, gate `D3.<k>` | before a step | that step and every later one not made; table and shortfall printed; records kept; status 4 (A2) |
| Preflight, during a build or T5 | `avail` below the admitting gate's margin | step stopped, "exceeds available space", lower bound printed; status 4 (A4) |
| Preflight, `DM` | after the builds | status 4; no passing `DM`, so no S (A5, item 4; PRE 2.2) |
| Run, start of an invocation or before a shard | 15.8 checks 2, 3 | **unchanged**: retryable refusal (14.5), table printed (S2:751–752) |
| Run, any shard | a watch sample below `margin(f)` or `iavail` floor, an item above its need, or a space string in a child's standard error | **stricter**: space-suspect, always `error`; no 14.4 or 6.3 exception, no OOM retry, no interruption (A3, 16.1.5) |
| Run, a child gets `ENOSPC` | during a shard | `error` result, never an interruption or a retry, as before (A3) |

A preflight that ends with status 4 is not a run and creates nothing of a run. It may be made
again after the cause is removed; so may a completed one, but nothing is ever taken from the
better of two. Every preflight's log is kept and committed in S (`supplement/preflight/`), and
section 12 lists each one with its end. Every measured value in `MEASURED.md` and in `DM` (sizes,
times, peak memory, `Q`, `K`, `drop5`, startup phases) is the **largest over every preflight
that measured it**, completed or not; every test of item T must pass in the last one; and a
`fail` of T6 in any preflight is listed in section 12 with its cause, and blocks S until a
recorded change removes that cause and T6 passes again.

#### 16.1.5 No space-caused failure can be recorded as an outcome

This closes a hole that exists in S2 as written, independently of this amendment. Under S1:162–163,
a build that fails in step 3 is recorded `ok` with the outcome "not elaborated", after which
"no further correction is made" (PREREG:245) and the mutant counts "neither as caught nor as
missed" (PREREG:538); and an expected non-zero exit of 6.3 is recorded `ok` as its expected
outcome. S2 has no way to tell a failure caused by lack of space from an ordinary one, so a
full disk in step 3 or in a 6.3 step could be recorded as a registered outcome. Smaller headroom,
with `B_S` an estimate written exactly in step 3, would make this real. Two rules close it, and
both are taken: the space watch of A3, and `B_S` at `max(B3's estimate, 10 GiB)` in `DM` (A5,
item 4), so that the run's table before step 3 counts at least S2's planned value for it.

**Ways an outcome is recorded without a verified `ok` grid comparison.** From 14.4, 6.3, step 3
and 15.7, there are exactly these: (i) `ok` with "not elaborated" (step 3); (ii) `ok` with an
expected non-zero exit (6.3); (iii) an interruption, overrun or `interrupted-oom` retry, which
records nothing and recomputes. Every other row value ("caught", "not caught", "held", a first
cell, a count) is computed only from shards that are `ok` (S2:1101–1102). An `error` shard
makes its rows incomplete.

**Claim.** If a shard's child fails because a write on file system `f` lacked space (bytes,
inodes, or quota), the shard is space-suspect (A3), so it is an `error`, and none of (i)–(iii)
applies to it; so no row records it as caught, expected, held or "not elaborated". This holds
under one stated assumption (A-fast, below).

**Proof.**

0. *File systems.* Every area, `PRE` and `TMP` are on `ext4` or `xfs` (item E7, below); any
   other type is refused. On these, `df`'s `avail` and `iavail` are the space and inodes a
   write can use; on `btrfs` or `ZFS`, `ENOSPC` can come with `avail` to spare (metadata), and
   `btrfs` reports 0 inodes in all, so the proof would not hold there.
1. *Quota.* A quota failure (`EDQUOT`) is excluded before the run as far as item E6 (below) can
   see it; what E6 cannot see is disclosed there, and condition 4 still searches for
   `EDQUOT` and `Disk quota exceeded`.
2. *Inodes.* A write that fails for lack of inodes needs `iavail(f) = 0` at that moment. The
   watch samples `iavail(f)` every 5 s with a floor of `max(100,000, 1 %)`; a sample below it is
   condition 2.
3. *Bytes.* A write of `w` bytes that fails for lack of bytes needs `avail(f, t) < w` at a
   moment `t` during the shard. By A5, item 5, `margin(f) ≥ 2 · wmax`, so unless one write is
   larger than twice the largest file the same tools wrote in the preflight, `w < margin(f)`
   and `avail(f, t) < margin(f)`. A single write of at least `margin(f)` fails without lowering
   `avail`, so only condition 4 can catch it; it is part of A-fast. Let `s ≤ t < s + 5 s` be the samples around
   `t`. If any sample of the shard is below `margin(f)`, condition 1 holds. Otherwise `avail`
   fell from at least `margin(f)` to below `w` within one 5 s interval, and rose above
   `margin(f)` again by the next sample. By A5, item 5, `margin(f) ≥ 4 · drop5(f)`: that fall is
   at least four times the largest fall between two samples seen in any preflight step on that
   file system.
4. *Reports.* Independently of 3, a child that receives `ENOSPC` and reports it prints one of
   the space strings, as far as item E8 shows: E8 made `lean`, `lake`, the C compiler and
   `python3` write to `/dev/full` (which always gives `ENOSPC`) and added every string they
   printed. Lean's `IO.Error` may render the errno as `resource exhausted (error code: 28, …)`,
   hence `error code: 28`. A report through a path E8 did not exercise is part of A-fast. A write through a memory map ends with `SIGBUS`,
   which is an abnormal exit, an `error` already (15.7).
5. *Overgrowth.* The proof does not rest on condition 3. If the shortage came from items
   writing more than their needs, the excess must have used up the margin that the check before
   the shard left free, so `avail` fell below `margin(f)`; step 3 then applies, through
   condition 1 (or A-fast for a fall inside one interval). Condition 3 adds a check after the
   shard; its threshold of half the margin, on the total, keeps it from firing on a small
   overgrowth that could not have caused a shortage.
6. A space-suspect shard is `error` whatever its end (A3); (i) and (ii) need `ok`, and (iii)
   needs an interruption, so none applies. ∎

**A-fast, the one assumption, flagged.** The proof fails only if all of these hold at once: a
transient write that lowers `avail(f)` by about `margin(f)` (at least 1 GiB, and at least four
times anything seen in the preflight) and frees it again within one 5 s interval, or a single
write of at least `margin(f)` (more than twice the largest file seen in the preflight); a child
that then fails without printing any of the space strings; and no excess left on the file
system of at least half the margin. The run's
own items are the tools measured in the preflight (Lean, Lake, the C compiler, Python), on the
same inputs or their registered siblings, under exclusive use of the machine. The assumption is
disclosed in the report of every row that rests on step 3 or 6.3. The reviewer may tighten the
watch to 1 s, which shrinks the window fivefold and changes nothing else.

**Items E6–E8** (added to 15.10, E). None of them reads an input of the trial, so none observes
a result.

- **E6, quota.** For each file system that holds an area, `PRE` or `TMP`: whether its mount
  options in `/proc/self/mounts` include `usrquota`, `grpquota`, `prjquota`, `quota`,
  `uquota`, `gquota` or `pquota`; on `ext4`, whether `tune2fs -l` of its device lists the
  feature `quota` or `project` (the `tune2fs -O quota` feature need not show in the mount
  options), and `quotaon -p` where it is installed; on `xfs`, `xfs_quota -c state` where it can
  be run. Printed as `quota yes|no|unknown` per area label, with which checks could be run. Any
  `yes` is a refusal of the preflight (status 4) and, in the run, a retryable refusal (14.5).
  An `unknown` (for example `tune2fs -l` not readable without privilege) is listed in section 12
  and disclosed in the report of every row that rests on step 3 or 6.3.
- **E7, file-system type.** Every area, `PRE` and `TMP` must be on `ext4` or `xfs`
  (`stat -f -c %T`). Any other type, `btrfs`, `zfs`, `tmpfs` and `overlay` included, is a
  refusal of the preflight (status 4) and, in the run, a retryable refusal (14.5). This
  replaces, and is stricter than, 15.8's list of refused types for `RUN_DIR`.
- **E8, how the tools report a full disk.** In `PREFLIGHT_DIR/work/`, each of `lean` (a dummy
  file, written by `shards.py`, that writes a line to `/dev/full` with `IO.FS.Handle`), `lake`
  (its standard output to `/dev/full`), the C compiler (a dummy C file compiled with
  `-o /dev/full`) and `python3` (a write to `/dev/full`) is run once. Their exit statuses and
  standard errors are recorded; every line that names the failure is printed, and the strings
  it contains are added to the space strings of 15.8 (condition 4) in `MEASURED.md`. A tool
  that exits 0 or prints none of them is printed as `silent` and disclosed under A-fast.

---

### 16.2 Change B (T-1): a longer window, outside the tool's two-hour stop

#### 16.2.1 The idea

The window `BUD` = 6,000 s exists because an invocation could be a background task of the
experimenter's tool, which stops such a task at 7,200 s (S1:13–17; S2:117–119, 433). If every
invocation is started **detached**, as PREREG 8.1 originally required (PREREG:526–530), that
stop does not apply, and `BUD` can be longer. The start rule stays S1's (`e + ⌈1.5 · est_max⌉ ≤
BUD`); only the constant changes. This starts shards that S1's 100-minute window would not start,
so it is a new exception to 15.12 and is listed for review.

#### 16.2.2 New constants

| Name | S2 | Now (approved 2026-12-22) | Why this value |
| --- | --- | --- | --- |
| `BUD` | 6,000 s (100 min) | **22,200 s (370 min)** | With `UP ≤ 600 s`, `FRESH ≥ 360 min = ⌈1.5 · 4 h⌉`, so any build that finishes within the preflight's 4 h cap (S2:870) is not unrunnable by plan |
| `DEAD` | `BUD` + 600 s = 6,600 s, "below the tool's 7,200 s stop" | **`BUD` + 600 s = 22,800 s**, the driver's own timer, tied to no external stop | Same 600 s grace as S2. Its basis is redefined (B3) |
| `UP` | from T5, ×2, ≥ 300 s | unchanged, and T5 gains the launcher's start as a phase | — |
| `FRESH` | `BUD − UP` | unchanged formula | — |
| factor | 1.5 | unchanged | — |
| `CEIL` | 216,000 s | unchanged | — |

`BUD` = 22,200 s was approved by the maintainer on 2026-12-22 at 12:03 UTC. The argument of
16.5 holds for any value fixed before the preflight, provided T6 is run with it.

**When the rationale fails.** The value covers a build of up to 4 h only while `UP ≤ 600 s`.
If T5 gives `UP > 600 s`, or if the `build` kind's planned estimate (the largest of B1, B2 and
B3, S2:952) gives `⌈1.5 · P⌉ > FRESH` (B3's estimate is the control build plus ten times the
largest per-mutant time, S2:943–944, so it can exceed 4 h even when every single build is
within its cap), **`BUD` is not extended**, during or after the preflight. The rules of 15.7
apply as written: P1 prints the kind as "unrunnable in advance", and the run would end
`ended-infeasible` at that build shard (steps 1–5), as the maintainer has accepted. Any other
value of `BUD` would be a new change before S, listed in section 12 with the item that led to
it, and reviewed.

#### 16.2.3 Replacement texts

**B1. S2:60** (symbols table). Replace:

> | `BUD` | the invocation budget of 14.7 (100 min) |

with:

> | `BUD` | the invocation budget (15.7): 22,200 s, in place of 14.7's 100 min |

**B2. S2:104–106 and S2:117–119** (15.2). Replace S2:104–106:

> - **Section 8.1 for this supplement.** Two of its items are replaced: "Detached from the start"
>   (with its "never as a background task") and "a restart is a supplementary run". They are
>   replaced by 14.5, 14.9 and this section. Every other item of 8.1 stays, in full:

with:

> - **Section 8.1 for this supplement.** One item is replaced, "a restart is a supplementary
>   run", and one is narrowed: in "Detached from the start", only "started once" is replaced.
>   Both are replaced by 14.5, 14.9 and this section. "Detached from the experimenter's tool and
>   terminal" and "never started as a background task of the tool" **stay**, and apply to every
>   invocation and to the preflight. Every other item of 8.1 stays, in full:

and replace S2:117–119:

> - An invocation may be started detached, or as a background task of the experimenter's tool. In
>   both cases the budget `BUD` and the driver's deadline (15.7) apply. The deadline lies below the
>   tool's two-hour stop of a background task.

with:

> - **The launcher**, fixed now. Every invocation is started only by `check-supp.sh --detach`,
>   and the preflight only by `tools/shards.py preflight --detach`. The launcher starts the
>   driver in a new session (`setsid`), with standard input, output and error away from any
>   terminal (`< /dev/null > /dev/null 2>&1`), writes its PID to `RUN_DIR/run.pid` (for the
>   preflight, `PREFLIGHT_DIR/run.pid`), and returns.
> - **Who starts it, and from where.** The operator (the maintainer, or a person the maintainer
>   names in section 12) types the launcher's command in a plain terminal of the machine, or
>   starts it from a service manager unit of that machine. It is **never** started from a shell,
>   command or background task of the experimenter's tool, **even with `setsid`**: whether such
>   a tool stops the whole process tree or control group of its commands is not known here, and
>   `setsid` does not leave a control group. It is never started under a supervisor that has a
>   time limit at or before `DEAD` + 120 s, or that stops it when a terminal or login session
>   ends. The launcher prints, and the ledger's `start` line records, its parent's command name
>   and its control group path, redacted to their last component (15.9). Before the preflight,
>   the operator records in `MEASURED.md` the process names of the experimenter's tool; a
>   launcher whose chain of parent processes contains one of them is a refusal with **status 5**
>   (status 3 is the held lock, status 4 a disk refusal). Item T6
>   (15.10) shows the way of starting before S, on the machine that will run S, and the run's
>   invocations are started the same way.
> - The budget `BUD` and the driver's deadline `DEAD` (15.7) apply to every invocation.
> - An invocation that is lost nevertheless is an interruption with `cause=lost` (15.7). It feeds
>   only `S`, so it can delay a start but never shorten one; a shard blocked by it alone is
>   labelled `signal` and reported as a stop after a result was seen.

**B3. S2:432–433** (15.7, constants). Replace the two rows:

> | `BUD` | the invocation budget of 14.7: 6,000 s (100 min) |
> | `DEAD` | the driver's deadline: `BUD` + 600 s = 6,600 s, below the tool's 7,200 s stop of a background task |

with:

> | `BUD` | the invocation budget: 22,200 s (370 min). It replaces 14.7's 100 min, a change of S1 listed for review in 15.13. The start test, the estimate and the factor 1.5 are S1's |
> | `DEAD` | the driver's deadline: `BUD` + 600 s = 22,800 s. It is the driver's own timer and rests on no external stop. The launcher of 15.2 has no stop of its own at or before `DEAD` + 120 s, as item T6 (15.10) shows |

**B4. S2:615–617** (15.7, "An unrunnable shard", last bullets). Replace:

> - `BUD`, `DEAD`, `UP` and the factor 1.5 are never changed during a run.
> - **Under S1 these shards would be paused for ever.** S2 gives them an end, and starts nothing
>   that S1 would not start.

with:

> - `BUD`, `DEAD`, `UP` and the factor 1.5 are never changed during a run.
> - **Under S1 these shards would be paused for ever.** S2 gives them an end. Against S1, 15.7
>   starts a shard that S1's rule would not start in two cases only, both listed for review in
>   15.13: `2.build.T` on the reuse estimate (above), and a shard with
>   `6,000 s < e + need_max ≤ BUD`, because `BUD` replaces 14.7's 100 min. In both cases the
>   start test is S1's own, `e + ⌈1.5 · est_max⌉ ≤ BUD`, with S1's estimate (extended by `O` and
>   `S`, never lowered) and S1's factor.

**B5. S2:647–673** (15.7, boundary cases). Replace the paragraph and table with:

> **Boundary cases**, fixed now. They use `BUD` = 370 min and, as an example, `UP` = 5 min, so
> `FRESH` = 365 min, and the largest estimate that can start is 243 min 20 s. The preflight
> repeats these cases with its own `UP` (15.10, item T1).
>
> | Planned | Measured (`V`, `O`, `S`) | `need_max` | `e` | `A` | First shard of the invocation? | Decision |
> | --- | --- | --- | --- | --- | --- | --- |
> | 30 min | — | 45 | 324 min | small | no | start (369 ≤ 370) |
> | 30 min | — | 45 | 325 min | small | no | start (370 ≤ 370) |
> | 30 min | — | 45 | 326 min | small | no | pause (371 > 370; fits fresh) |
> | 30 min | — | 45 | 326 min | small | yes | pause, `stalled` |
> | 243 min 20 s | — | 365 | 5 min | small | yes | start (370 ≤ 370) |
> | 243 min 21 s | — | 365 min 2 s | 0 | small | yes | unrunnable, `planned` (365:02 > 365) |
> | 246 min 40 s | — | 370 | 0 | small | yes | unrunnable, `planned` (370 > 365; no invocation starts at 0) |
> | 250 min | — | 375 | 0 | small | yes | unrunnable, `planned` |
> | 12 min | `V` = {250} | 375 | 3 min | small | yes | unrunnable, `one-measurement` |
> | 12 min | `V` = {250, 245} | 375 | any | small | any | unrunnable, `two-measurements` (`need_2` = 367:30 > 365) |
> | 12 min | `V` = {14}, `O` = {20} (started late, overran) | 30 | 3 min | small | yes | start (first shard) |
> | 12 min | `V` = {14}, `O` = {20} | 30 | 40 min | small | no | pause (one overrun: first shard only) |
> | 12 min | `O` = {20, 375} | 562:30 | any | small | any | unrunnable, `overruns` |
> | 12 min | `V` = {14}, `S` = {250} | 375 | any | small | any | cannot start, `signal`: a stop after a result was seen |
> | 12 min | `V` = {14}, `S` = {50} | 75 | 3 min | small | yes | start (78 ≤ 370) |
> | 30 min | — | 45 | 10 min | 59 h 15 min 1 s | no | ceiling |
> | 30 min | — | 45 | 10 min | 59 h 15 min | no | start (= 60 h) |
> | 250 min | — | 375 | 0 | 59 h 30 min | yes | unrunnable, `planned` (test 1 before test 2) |
>
> The ceiling rows take `RES` = 0, as in step 8. Before step 8, the same rows hold with `A`
> lowered by `RES` (15.6a).

Every row of S2's table has its counterpart here, scaled to the new `BUD`; the ceiling rows are
unchanged.

**B6. S2:987–1004** (15.10, T5): add a phase at the head of T5's list:

> - the launcher's start: from the launcher's own start to the driver's first ledger read;

**B7. After S2:1004** (15.10, end of item T): add item T6:

> 6. **The launcher, in real time** (not scaled).
>    - **What.** One dummy invocation with one dummy shard `pf.long`, whose work is a `sleep`
>      longer than `DEAD`. Its driver is the driver of the run, with a dummy manifest and a dummy
>      shard list under `PREFLIGHT_DIR`.
>    - **Who and when.** The operator starts it by the launcher of 15.2, in the way the run's
>      invocations will be started (15.2, "Who starts it"), right after gate `D3.0` passes. It
>      runs while the other items are made: it uses no CPU and writes under 1 MiB.
>    - **What it must not do**, as every preflight item (S2:800–803): it creates no run manifest
>      and no run ID, writes into no `RUN_DIR`, posts nothing, pushes nothing (its publication
>      step has no remote, not even a local bare one), and reads no repository setting.
>    - **Its records** go to `PREFLIGHT_DIR/log/t6/` (its dummy ledger, heartbeat, launcher
>      record and invocation log), which is kept with the preflight's records and never deleted
>      (S2:877–882). Only its `sleep` scratch is in `PREFLIGHT_DIR/work/`.
>    - **When the preflight ends early.** On any exit of the preflight (status 4, a cap, an
>      error or a signal), the preflight sends `SIGTERM` to T6's process group, then `SIGKILL`
>      after 30 s, records `t6 stopped <reason>` in its log, and prints T6 as `not completed`.
>      A preflight with T6 `not completed` cannot support S.
>    - **Pass.** Judged on the budget clock alone (`CLOCK_BOOTTIME`, the clock of `e`, 15.6):
>      the dummy ledger shows `overrun pf.long cause=deadline` with `e ≥ DEAD`, then `paused`
>      and `invocation-end`, and the heartbeat file was written at least every 60 s of
>      `CLOCK_BOOTTIME` throughout. `CLOCK_MONOTONIC` and the suspend time are printed but do not
>      decide the pass, so a short suspend does not fail it; a suspend of more than 60 s is
>      printed and listed in section 12, since in the run it would relabel an end (15.7).
>    - **Prints** `pass`, `fail` or `not completed`, both clocks at the overrun, the suspend
>      time, the largest gap between heartbeats, and the launcher's parent and group (redacted).
>      It takes about 6 h 20 min, within the preflight's 8 h cap. A `fail` means that an
>      invocation cannot be held for `BUD` on this machine: S is not made until a change
>      recorded in section 12 removes the cause and T6 passes again.

**B8. S2:1028–1038** (15.10, P1). No change of text. With `BUD` = 22,200 s, P1's test
`need ≤ FRESH` and its `2.build.T` line are printed against the new `FRESH`.

---

### 16.3 Order of the pre-S measurements that this makes possible

Under S2, on a machine without about 73 GiB free, D3 refuses and none of B1–B5 or T5 can be
measured (REDUCE 4, item 1). Under this amendment, with every area on one file system, the
preflight can start with about 33.0 GiB free (`D3.0`, which still counts B1's own items at
S2's planned values) and goes on as long as each gate passes. The order
of execution is (the printed order of 15.10 stays E, D, B, T, C, P):

0. Before anything: this text, `tools/shards.py` and `check-supp.sh` (with the launcher) are
   committed to the branch of S, and the estimation-build text is committed (S2:838). The
   preflight is started by its launcher (B2).
1. **E1–E8** (environment; E6 quota, E7 file-system type, E8 the full-disk strings of 16.1.5),
   **D1–D2** (areas, file systems, `avail`). Nothing is written except by E8, which writes its
   dummy files under `PREFLIGHT_DIR/work/` and runs `lean`, `lake`, the C compiler and
   `python3` on them only, writing to `/dev/full`.
2. **`D3.0`**, then the start of **T6** (it runs in the background of the preflight, for
   about 6 h 20 min).
3. **B1**, T from nothing: time, peak memory, `B_T`; then `R0`, the content list and `H`.
   This decides whether `⌈1.5 · P_T⌉ ≤ FRESH` and so whether the reuse rule is needed at all.
4. **`D3.1`**, then **B2**: `B_P`, `E`, build time.
5. **`D3.2`**, the hash check of `Mutants/M1–M14.lean` (writes nothing), then **B3**, the
   estimation build: `B_S` estimate and build-time estimate, observing only what 15.9 allows.
6. **`D3.3`**, then **B4**: `C` and its build time; the copy is deleted afterwards.
7. **`D3.4`**, then **B5**: `K` (local clone); `Q` is the peak seen over B1–B4.
8. **`DM`**, the binding table: measured values (the largest over every preflight), `B_S` at
   least 10 GiB, and the margin raised to `4 · drop5(f)` where that is larger.
9. **T1–T4** on dummy shards (scaled time), then the gate of T5 and **T5** (startup at
   end-of-run sizes, five times), which fixes `UP` and `FRESH`.
10. **C1–C5** (read only), at any point; C is repeated just before S (PRE 2.1).
11. The end of **T6**; then **P1–P4**, the projection with the measured values and the new
    `FRESH`.

None of these observes a formal result. The forbidden list of 15.9 (S2:794–808) is unchanged:
no grid or subset cell, no inspection mode, no oracle `grid` or `subset`, no comparison, no
build or elaboration of M2c, M4c, M10c, M11c or SV, no message of a mutant's build. `L` is not
measured. The per-block grid time still cannot be measured before S.

---

### 16.4 Consequential edits (the exception list, review lists, checklist)

#### 16.4.0 S2:82–90 (15.1a): a row added

> | R1 | Disk gate and window, after the reduction study | The preflight's disk gate is staged by measured sizes, each step's own items at S2's planned upper values; `DM` is binding, with `B_S` at least 10 GiB; a space-suspect shard is always `error`. `BUD` = 22,200 s and `DEAD` = `BUD` + 600 s, for invocations started only by the operator through a detached launcher, tested by T6. The evaluation criteria are unchanged; the formal run is held until the environment exists; no billing, no external environment, no destructive deletion | 15.2, 15.7, 15.8, 15.9, 15.10 D, E6, T6 |

#### 16.4.1 S2:39–44 (header, "What it does not change")

Replace:

> - No rule of sections 8 or 14 is loosened, with three exceptions listed for review in 15.13:
>   - the resume correction of 14.8 (15.8);
>   - the no-op rebuild time for a build of T longer than the window, only after a content-hash
>     check (15.7). The maintainer decided it on 2026-12-22;
>   - the driver's own deadline, an interruption rather than an `error` (15.7). The maintainer
>     approved this change explicitly on 2026-12-22, with the limits of 15.7.

with:

> - No rule of sections 8 or 14 is loosened, with four exceptions listed for review in 15.13:
>   - the resume correction of 14.8 (15.8);
>   - the no-op rebuild time for a build of T longer than the window, only after a content-hash
>     check (15.7). The maintainer decided it on 2026-12-22;
>   - the driver's own deadline, an interruption rather than an `error` (15.7). The maintainer
>     approved this change explicitly on 2026-12-22, with the limits of 15.7;
>   - the invocation budget `BUD` of 22,200 s in place of 14.7's 100 min, with S1's start test,
>     estimate and factor, for invocations started only by the detached launcher of 15.2 (15.7).
>     The maintainer decided it on 2026-12-22, after the reduction study.
>
>   The preflight's staged disk gate (15.10, item D3) changes S2's own gate, not a rule of
>   sections 8 or 14. It is listed for review (15.14) because it can be read as loosening.
>   One rule of section 14 is **tightened**: a space-suspect shard (15.8) never gets the
>   exceptions of 14.4 and is always an `error`.

#### 16.4.2 S2:1119–1124 (15.12, second bullet)

Replace:

> - No rule of sections 0–14 is loosened, except the three listed in 15.13 for review. 15.7 starts
>   a shard only when S1's rule would start it, with one exception: `2.build.T` on the reuse
>   estimate `H + R0`, after the content-hash check (15.7). It ends shards that S1 would pause for
>   ever. 15.8 asks for
>   less free space at a resume than 14.8 did, which is the listed correction. It never asks for
>   less than the true need.

with:

> - No rule of sections 0–14 is loosened, except the four listed in 15.13 for review. 15.7 starts
>   a shard only when S1's rule would start it, with two exceptions: `2.build.T` on the reuse
>   estimate `H + R0`, after the content-hash check (15.7); and a shard with
>   `6,000 s < e + need_max ≤ BUD`, because `BUD` = 22,200 s replaces 14.7's 100 min, with S1's
>   own start test, estimate and factor (15.7). It ends shards that S1 would pause for ever.
>   15.8 asks for less free space at a resume than 14.8 did, which is the listed correction. It
>   never asks for less than the true need. The preflight's disk gate is staged (15.10, item
>   D3); in the run, 15.8's checks use `DM`'s measured table, with `B_S` at least 10 GiB. A
>   space-suspect shard is always an `error` (15.8), which tightens 14.4.

The deletion list (S2:1125–1132) is unchanged. Only T6's `sleep` scratch is under
`PREFLIGHT_DIR/work/`, which is already on it; T6's records are under `PREFLIGHT_DIR/log/t6/`
and are never deleted, nor is `RUN_DIR/stderr/`. REDUCE's D-3 (deleting module outputs) is not
adopted.

#### 16.4.3 S2:1141–1161 (15.13): rows replaced or added

Replace the 8.1 row (S2:1145) with:

> | 8.1 | one item replaced ("a restart is a supplementary run") and one narrowed (only "started once" of "Detached from the start") for this supplement, by 15.2. "Detached" and "never as a background task" stay, for every invocation and the preflight, through the launcher of 15.2. Every other item listed there stays |

Replace the 8.3 row (S2:1147) with:

> | 8.3 | the bound of step 0 is replaced by 15.8. **`B_S` changes from "measured" to estimated** (15.10, item B3), because the corrected mutants and SV may not be built before S. Before S, the preflight's gate before each step counts the measured items at their measured sizes and the step's own items at S2's planned upper values (15.10, item D3); the binding table is `DM` (S2's item "D4", renamed), with measured values only and `B_S` at least 10 GiB. `MEASURED.md` also records the preflight items of 15.10 |

In the 14.3 row (S2:1150), after "the clocks of 15.6", add:

> ; the launcher of 15.2 and the result of item T6 (15.10); `drop5(f)` and the margin per file system (15.10, D5); the result of the search for the space strings (15.8)

In the 14.4 row (S2:1151), append:

> . **Tightened (2026-12-22):** a space-suspect shard (15.8) is always `error`; the exceptions of 14.4 (the expected exits of 6.3, a build that fails in step 3) and the OOM retry never apply to it. Each child's standard error is also kept in `RUN_DIR/stderr/`, mode 0400, searched only for the space strings

In the 14.5 row (S2:1153), append:

> ; an area, `PRE` or `TMP` on a file system with a quota (15.10, E6) or of a type other than `ext4` or `xfs` (E7); a launcher started from the experimenter's tool, which exits with status 5 (15.2)

Replace the 14.7 row (S2:1155) with:

> | 14.7 | the start rule becomes 15.7. The time report carries no decision (15.6). The kinds and their planned estimates are those of 15.7. **Change, decided by the maintainer on 2026-12-22:** `2.build.T` may use the no-op rebuild time only after the content-hash check of 15.7. Listed for review. **Change, decided by the maintainer on 2026-12-22 after the reduction study:** the budget of 100 min becomes `BUD` = 22,200 s, for invocations started only by the launcher of 15.2; the start test `e + ⌈1.5 · est_max⌉ ≤ BUD`, the estimate and the factor are S1's. Listed for review. The repeats' time is reserved (15.6a) |

#### 16.4.4 S2:1168–1171 (15.14, first two bullets)

Replace:

> - that no rule of sections 0–14 is loosened, other than the 14.8 correction, the driver's
>   deadline and the reuse estimate of `2.build.T`, and that the three are acceptable and limited
>   as written;
> - that 15.7 starts nothing that S1's rule would not start, and checks the decision order, the
>   labels, the deadline, the stalled-start rule, the scope of an unrunnable shard and every row of
>   the boundary table;

with:

> - that no rule of sections 0–14 is loosened, other than the 14.8 correction, the driver's
>   deadline, the reuse estimate of `2.build.T` and the budget `BUD`, and that the four are
>   acceptable and limited as written;
> - that 15.7 starts nothing that S1's rule would not start, apart from the two cases of 15.12,
>   and checks the decision order, the labels, the deadline, the stalled-start rule, the scope of
>   an unrunnable shard and every row of the boundary table;
> - that the staged disk gate (15.10, item D3) admits no step that 15.9 forbids, leaves `DM` and
>   15.8's run checks unchanged, counts the admitted step's items at S2's planned upper values,
>   and sends a step `SIGTERM` within 5 s of a sample below the margin;
> - that a space-suspect shard (15.8) is always an `error`, that no failure caused by lack of
>   space can be recorded as caught, expected or "not elaborated" (except under the disclosed
>   assumption A-fast), and that `B_S` counts as at least 10 GiB;
> - that the launcher (15.2) and item T6 show, on the machine of S, that an invocation can run
>   for `BUD` without an external stop;

#### 16.4.5 NOTES

- **NOTES:32** (row 11): replace "`DEAD` (110 min)" with "`DEAD` (`BUD` + 600 s, 15.7)".
- **NOTES:92–94** (question 8): replace "of the planned disk values of D3" with "of the planned
  disk values of D3 (now per step), of the 5 s sampling of the space guard and watch, of the
  `iavail` floor and the factor 4 on `drop5` (15.8, 15.10), of `BUD` = 22,200 s (15.7)".
- **NOTES:95** (question 9): replace with "9. **`ENOSPC` during a shard** stays a permanent
  `error` under S1's B3, and a space-suspect shard is always `error` (15.8). S2 does not loosen
  that; S3 tightens it."

- **NOTES:105–106**: replace

  > - **15.7 in full:**
  >   - that it starts nothing S1 would not start;

  with

  > - **15.7 in full:**
  >   - that it starts nothing S1 would not start, apart from the two listed cases: the reuse
  >     estimate of `2.build.T`, and `BUD` = 22,200 s in place of 100 min (15.12);
  >   - that the launcher (15.2) is detached, and that item T6 shows an invocation can run for
  >     `BUD` on the machine of S;

- **NOTES:125–126**: replace

  > - **The three exceptions to "nothing loosened"**, now including the content-hash reuse for
  >   `2.build.T` (15.7).

  with

  > - **The four exceptions to "nothing loosened"**, now including the content-hash reuse for
  >   `2.build.T` and the budget `BUD` (15.7).
  > - **The staged disk gate (15.10, D3)**: that it changes only the preflight, and that `DM` is
  >   the binding table.
  > - **The space watch (15.8)**: that a space-suspect shard is always `error`, and the
  >   assumption A-fast.

- Add two rows to the table "Changes against S1, with reasons" (after NOTES:47):

  > | 27 | The preflight's disk gate D3 is staged: before each step, the rule of 15.8 with earlier items at measured sizes and the step's own items at the planned upper values; `DM` (renamed from D4), with measured values only and `B_S` ≥ 10 GiB, is binding. The space guard samples every 5 s | 15.8, 15.9, 15.10 D | Maintainer's decision, 2026-12-22, after the reduction study: D3 needed about 73 GiB before any build, against an estimated true need of a fraction of that |
  > | 27a | Space-suspect shards (watch every 5 s, `iavail` floor, overgrowth, space strings) are always `error`; no 14.4 exception; quota refused | 15.8, 15.10 E6 | Review of the S3 draft: S2 could record a space-caused failure in step 3 or 6.3 as a registered outcome |
  > | 28 | `BUD` = 22,200 s and `DEAD` = `BUD` + 600 s, for invocations started only by a detached launcher; item T6 tests it in real time | 15.2, 15.7, 15.10 T | Maintainer's decision, 2026-12-22, after the reduction study: outside the tool's two-hour stop, fewer invocations, and a build of T up to the preflight's cap is not unrunnable by plan |

#### 16.4.6 Record paragraph, to append to S2's 15.15

> **After the reduction study (2026-12-22).** The maintainer decided to stage the preflight's
> disk gate by measured sizes and to lengthen the invocation window outside the tool's two-hour
> stop. The planned upper values of D3 were struck; D3 became the staged gates `D3.0`–`D3.4`,
> each counting the step it admits at S2's planned values, and the measured table (renamed `DM`)
> became an explicit refusal with `B_S` at least 10 GiB. The space guard samples every 5 s, and a
> space-suspect shard is always an `error`. `BUD` became 22,200 s and
> `DEAD` `BUD` + 600 s, every invocation and the preflight are started by a detached launcher,
> and item T6 tests it. The boundary table was scaled. The exception lists of 15.12, 15.13 and
> 15.14 gained the budget. The earlier mentions of the tool's two-hour stop in this section
> describe the drafts they reviewed and are kept as written.

#### 16.4.7 `PRE-RUN.md`

- **PRE:75–77**: replace

  > - [ ] D3 passed **before any build**: for every file system, `avail(f) ≥ need(f) + margin(f)`
  >       at the planned upper values. With every area on one file system that is about
  >       58.3 GiB of need plus a 25 % margin, so about **73 GiB free**.

  with

  > - [ ] Every staged gate `D3.0`–`D3.4` passed before its step, with measured sizes for the
  >       items measured so far and S2's planned upper values for the step's own items (15.10,
  >       item D3). With every area on one file system, `D3.0` needs about **33.0 GiB free**;
  >       the later gates need what their items need and do not hold yet, plus the margin.
  > - [ ] E6: no area, `PRE` or `TMP` has a quota (`yes` refuses); each `unknown` is listed in
  >       section 12 and disclosed for the rows that rest on step 3 or 6.3.
  > - [ ] E7: every area, `PRE` and `TMP` is on `ext4` or `xfs`.
  > - [ ] E8 ran; the space strings (the fixed five and those E8 found) are in `MEASURED.md`, and
  >       were searched for in the committed inputs, with the result recorded; each `silent`
  >       tool is disclosed under A-fast.

- **PRE:78–80**: replace "D4, after the builds: the same table with the measured" with "`DM`
  (S2's D4, renamed), after the builds: the same table with the measured", replace "`B_S`
  (estimated, 15.10 B3)" with "`B_S` (at least 10 GiB, or B3's estimate if larger)", and append
  "Each value is the largest over every preflight; the margin is at least `4 · drop5(f)`. A
  short `DM` ends the preflight with status 4, and S is not made."
- **PRE:81**: replace with "- [ ] No step of the preflight was stopped by the space guard of
  15.9 (sampled every 5 s)."
- After **PRE:112**, add: "- [ ] T6 passed: a dummy invocation started by the operator through
  the launcher of 15.2, outside the experimenter's tool, reached `e ≥ DEAD` on `CLOCK_BOOTTIME`
  and ended by the driver's own deadline, with heartbeats every 60 s; no T6 of any preflight
  failed without a recorded cause and a later pass."
- **PRE:126**: replace with "- [ ] The whole preflight stayed within 8 h, was started by its
  launcher (15.2), and used no paid machine or service."
- **PRE:167–170**: replace

  > What is missing is a machine of the maintainer's own with about 73 GiB free on a local file
  > system (or the measured need plus its margin, once D4 is known), kept for the run's whole
  > length, with no other heavy work, and with `RUN_DIR` on durable storage. None of this needs a
  > paid service.

  with

  > What is missing is a machine of the maintainer's own with, on a local file system with no
  > quota, about 33.0 GiB free to begin the preflight and `DM`'s `required` for the run
  > (estimated at about 30–32 GiB with the floors of `B_S`, `E`, `C` and `K`), kept for the run's whole length; a detached launcher that no external
  > stop reaches before `DEAD` + 120 s (T6); no other heavy work and no suspend; and `RUN_DIR`
  > on durable storage. None of this needs a paid service.

- **PRE:159** (table of section 4, the disk row): replace "No: D3 needs about 73 GiB at the
  planned values, and even S1's fixed terms (`G` and the 1 GB reserve) need about 2.3 GB" with
  "No: the first staged gate `D3.0` needs about 33.0 GiB, the run about 30–32 GiB (estimate),
  and even S1's fixed terms (`G` and the 1 GB reserve) need about 2.3 GB".
- After **PRE:32–34** (end of the registration text's first paragraph), add:

  > **Maintainer's decisions after the reduction study (2026-12-22).** The preflight's disk gate
  > is staged by measured sizes, and `DM` is binding (15.8, 15.10 D). A space-suspect shard is
  > always an `error` (15.8). The invocation budget is
  > `BUD` = 22,200 s with `DEAD` = `BUD` + 600 s, for invocations started only by a detached
  > launcher, tested by item T6 (15.2, 15.7). The start rule, its factor 1.5, the ceiling and
  > every evaluation criterion are unchanged.

---

#### 16.4.8 Further edits made while applying

These follow from the texts above and add no new rule beyond them:

- **S2, status (after S2:6):** a paragraph that names this amendment, its approval time, and
  that `CEIL` and the criteria are unchanged.
- **S2, 15.8 "Local file system" (after S2:758):** a sentence that item E7 narrows the list to
  `ext4` or `xfs`, as E7 itself says.
- **S2, 15.9 "Its records" (after S2:886):** the paragraph "Repeated preflights", the rule of
  16.1.4 (every measured value is the largest over every preflight; every log kept; a T6 `fail`
  blocks S until its cause is removed).
- **S2, 15.10 E (after S2:901):** items E6, E7 and E8 as written in 16.1.5, with the `TMPDIR`
  rule of 16.8 in E7.
- **S2, 15.13, the 14.13 row:** `supplement/AMENDMENT-S3.md` is added to section 2.
- **S2, references:** "1.4" and "A3, 1.5" in the applied texts point to 15.9 "Repeated
  preflights", 15.8 "Space during a shard" and 16.1.5; the 15.1a row R1 and the 15.14 item on
  A-fast name this amendment.
- **NOTES, introduction:** a sentence that names this amendment and its rows.
- **PRE, status and section 3:** this amendment is named beside S2; the review items of
  sections 1, 2.6 and 3 include S3. PRE:167–170 also requires `ext4` or `xfs` and `TMPDIR` on
  one where `/tmp` is `tmpfs` (E7).
- **Wording inside S2, meaning-preserving.** Because the texts now stand inside S2 itself,
  "S2's planned upper value(s)" and "S2's planned values" became "the planned upper value(s)"
  and "the planned values", and "S2's D3" became "the former (single) D3", in A1, A5, the 15.1a
  row R1, the 8.3 row of 15.13, 15.14 and the 15.15 paragraph; A5's "against about 73 GiB under
  S2" became "under the former single gate". The values meant are the same (15.10, item D3).
- **A1, consistency with A5 item 4:** "no planned value" became "no planned value other than
  its floors", since `DM` keeps the floors of `B_S`, `E`, `C` and `K`. Meaning-preserving.
- **15.9 "Repeated preflights" and PRE's `DM` item:** `wmax` is among the values taken as the
  largest over every preflight, and PRE's `DM` item says the margin is at least `4 · drop5(f)`
  **and `2 · wmax`**. A tightening in the same direction as A5 item 5, which already sets both.
- **E7 and 15.8:** E7's sentence "This replaces, and is stricter than, 15.8's list of refused
  types" (16.1.5) is stated in 15.8 itself ("Item E7 narrows this further … only `ext4` or
  `xfs`"), and dropped from E7 there. Same rule, one place.
- **E8:** "(condition 4)" after "the space strings of 15.8" was dropped, since 15.8 defines the
  space strings by name in condition 4. Meaning-preserving.

### 16.5 Every decision condition is unchanged

The changes touch two things only: **(A)** which preflight steps the disk gate admits, before
S; **(B)** the constants `BUD` and `DEAD`, and how an invocation is launched. Neither reads, nor
depends on, any outcome. Both are fixed before S and recorded in the manifest. So neither can be
tuned after a result is seen.

| # | Condition (source) | Why A cannot alter what can be concluded | Why B cannot alter what can be concluded |
| --- | --- | --- | --- |
| 1 | Predictions and falsifiers, computed before S by `tools/predict.py` from the registered oracle (PREREG 5) | the preflight's forbidden list is unchanged; nothing it measures enters `predict.py` | constants of time do not enter the oracle or the predictions |
| 2 | The cells: 637,632 per path, in cell order, in the 32 block ranges of the kinds (PREREG 5; S2:444–448) | not touched | not touched; a shard's range is fixed by its ID, not by the window |
| 3 | The checks and must-fail columns (PREREG 5) | not touched | not touched: a cell is checked by the same code whether the run is split or not (S1:21–22) |
| 4 | The stop rule "all observed", and the registered-rule cell at which "caught" is decided (PREREG:259–265) | not touched | not touched; 14.6 checks `observed` and the stop place per shard, independent of invocation boundaries (S1:334–341) |
| 5 | The order of section 7 and the shard list of 14.2 | the preflight is not a run and precedes step 1 | test order, shard IDs and paths unchanged; a longer window runs the same shards in the same order |
| 6 | Positive controls RC1–RC5, `GateControl`, the zero copy, SV (PREREG 6, 10) | the preflight may still only elaborate RC1–RC5 and `GateControl` without inspection (S2:784–786) | not touched |
| 7 | `6.oracle.range` and the repeats `8.repeat.pz`, `8.repeat.SV` (S1:349–366) | not touched | the repeat's rule is unchanged: one block chosen by `warm > 0` (S1:357–359), recomputed cold in fresh processes of a new invocation, compared with the original. **Estimate, not measured:** since an invocation keeps its harness processes across the grid shards of one path (S1:386–388), a longer invocation should run more blocks in the same processes, so more blocks have `warm > 0`. Whatever `warm` turns out to be, the rule decides "met", "not met" or "nondeterministic" exactly as before |
| 8 | Strict counting; "incomplete" for any row whose method is not met; no "partly held" (PREREG 8.1; S1:368–369) | not touched | not touched |
| 9 | Totals: an `infeasible` or unrun shard counts as nothing, its rows incomplete (S2:1093–1104) | not touched | not touched. Fewer shards may end `infeasible`, so more rows may be computed, but each computed row rests only on `ok` shards, by the same rule |
| 10 | End states (S2:1080–1091) | a preflight with status 4 is not a run (PREREG 8.1, first item) | not touched; each end state is reached by the same tests |
| 11 | The start rule `e + ⌈1.5 · est_max⌉ ≤ BUD`, with `est_max = max(P, V, O, S)` and the decision order (S2:487–512) | not touched | the form, the estimate, the factor and the order are unchanged; only `BUD`'s value changes, before S. No smaller estimate is ever used |
| 12 | The labels `planned`, `overruns`, `two-measurements`, `one-measurement`, `signal`, and the strict one-measurement rule (S2:588–623) | not touched | unchanged, compared with the new `FRESH`. The threshold moves; the rule does not. A shard that is unrunnable under the new `FRESH` is labelled exactly as before |
| 13 | Overruns: one overrun → first shard only; two → unrunnable (S2:560–567) | not touched | unchanged; `DEAD` keeps its offset of 600 s above `BUD` |
| 14 | What is never an interruption: a failure of the checked object, a check's timeout, a mismatch, an abnormal exit (S2:525–539) | kept, and **tightened**: a space-suspect shard is `error` whatever its end, so a lack of space can no longer reach the 14.4 exceptions (step 3's "not elaborated", 6.3's expected exits) or the OOM retry; proof in 16.1.5, with the one disclosed assumption A-fast | not touched; the deadline is still the driver's own timer only |
| 15 | Signal interruptions feed only `S`; `signal` is a stop after a result was seen (S2:569–575) | not touched | a lost detached invocation is `cause=lost`, already in `S` (S2:484–485, 544–545); it can delay but never shorten a start |
| 16 | Stalled starts (S2:577–586) | not touched | not touched; `UP` gains a measured phase, so it can only grow |
| 17 | Induced ends: suspend > 60 s, load > `WORKERS · 2`, another process > 10 % CPU (S2:625–642) | not touched | not touched; longer invocations are more exposed to a suspend, which can only turn an end into "a stop after a result was seen", the stricter label |
| 18 | The ceiling `CEIL` = 216,000 s of used time, the reserve `RES`, and what is cut first (S2:389–414) | not touched | not touched; `A` is the same sum. Fewer invocations mean fewer `UP` allowances, which spends less of the ceiling, but the ceiling and its order of cutting are the same |
| 19 | Disk in the run: `required(f) = remaining(f) + margin(f)` at every invocation and before every shard; the margin rule; `ENOSPC` = `error` (S2:701–768) | the rule is unchanged, on the measured table as in S2 (S2:924–925); the table is stricter (`B_S` at least 10 GiB, each value the largest over every preflight, margin at least `4 · drop5`). Headroom can be smaller than on a 73 GiB machine; 16.1.5 shows that a shortage then makes rows incomplete, and cannot make any row caught, expected, held or "not elaborated" | not touched |
| 20 | `2.build.T`'s reuse rule and answer 6 (S2:450–476) | not touched | unchanged; it applies only while `⌈1.5 · P_T⌉ > FRESH`, now less often |
| 21 | The preflight's allowed and forbidden lists and the estimation build (S2:778–838) | the gates decide only **whether** an allowed step is made, never **what** it observes. No forbidden step is added. The search for the space strings reads committed inputs only | T6 is a dummy-shard test (`sleep`), already allowed (S2:788); it creates no manifest or run ID, writes into no `RUN_DIR`, posts and pushes nothing (S2:800–801) |
| 22 | Redaction (S2:855–865) | `PRE` is a preflight-only label, written as `<PRE>/…`; E6 prints only `quota yes|no|unknown` and E7 the type; E8 prints tool messages about `/dev/full` only | the launcher's parent and group are printed by their last component only; T6's record follows the same redaction. The children's standard error in `RUN_DIR/stderr/` is redacted per 15.9 when copied (14.1), as A3 says |
| 23 | Channel (P2), nonce, no protection change, no CI (S2:122–343) | not touched | not touched |
| 24 | Void conditions and one run (14.9) | not touched | not touched; the launcher adds no file under `research/assurance-policy/` after S |
| 25 | (R) limited to this supplement; the registered verdict **incomplete** and runs 1–3 (S2:96–120; PREREG 0) | not touched | not touched; the restored "never as a background task" item only strengthens 8.1 |

**What can change, and why it is not a conclusion.** Under B, fewer shards end as "unrunnable"
or `ended-infeasible`, so more rows may reach a computed value instead of "incomplete". That
changes how many rows are decided, not how any row is decided: a decided row still rests only
on `ok` shards, computed by the same cells, checks and stop rule, and an undecided row is still
incomplete. Under A, more machines can run the preflight; no result is available to it. The
space watch can only turn an outcome into `error`, so it can only add incomplete rows.

---

### 16.6 Points that could be read as loosening

| # | Point | Assessment |
| --- | --- | --- |
| L1 | **The staged gate admits a preflight step that S2's D3 would have refused.** | **Flagged.** It loosens S2's own preflight gate, not a rule of sections 0–14. S2 says those values are "only a gate before any byte is built" and never used by the run (S2:921–925). Each gate still counts the step it admits at S2's planned upper values, so for that step it asks no less than S2; what is given up is that later steps' items are counted before they are reached, and each later step has its own gate. Beyond the planned value, the guard (5 s) sends `SIGTERM` within 5 s of a sample below the margin, and status 4 follows. `DM` is now an explicit refusal, which S2 left implicit (stricter). |
| L2 | **Less practical headroom in the run.** A machine that passed S2's D3 had about 73 GiB free, far above the measured need. Under A, a machine may have only `DM`'s `required`. | **Flagged, and closed by two tightenings.** No registered rule asked for more than `required(f)`; the headroom was a side effect. The review of this draft found that a lack of space in step 3 or in a 6.3 step could be recorded as "not elaborated" or as an expected exit (S1:162–163; PREREG:245, 538), a hole already in S2. Both fixes are taken: the run's space watch makes every space-suspect shard an `error` (A3), and `B_S`, the estimate written exactly in step 3, counts as at least 10 GiB (A5, item 4). 16.1.5 proves that no space-caused failure can then be recorded as an outcome, under one disclosed assumption (A-fast). The maintainer should still plan headroom above `DM`. |
| L3 | **`BUD` starts shards S1's 100 min would not start.** | **Flagged and listed** as the fourth exception (16.4.1–16.4.4). The start test, estimate and factor are S1's; only the constant changes, before S. S1's 100 min had one stated basis, the tool's two-hour stop (S1:13–17), which the detached launcher removes; T6 shows it on the machine. |
| L4 | **Fewer `one-measurement` ends.** A path-grid block measured at, say, 75 min ended its path under S2; under B it does not. | Not a loosening of the strict rule (answer 6): no measurement is excluded, the label rule is unchanged, only `FRESH` is larger. See condition 12 and 16.5's last paragraph. |
| L5 | **Fewer invocation boundaries.** | Not a loosening: an operator stop is still possible only under 8.1 with `stops.md` and a `stopped` line, and a signal end is still "a stop after a result was seen". Fewer boundaries give fewer natural points to stop. |
| L6 | **A lost invocation can lose a longer shard** (up to `DEAD`). | A cost, not a conclusion: the shard is recomputed (14.5), and its elapsed time enters `S`, which can only delay starts. |
| L7 | **The 8.1 item "never as a background task" is restored.** | Stricter. |
| L8 | **The space guard and the run's watch sample every 5 s.** | Stricter than S2's 30 s guard, and the run's watch is new. The watch's 5 s interval is the A-fast window (16.1.5); it may be shortened, never lengthened. |
| L9 | **A preflight may be repeated.** | S2 did not say. Stricter option taken: every measured value is the **largest over every preflight** that measured it, completed or not (16.1.4), so a repeat can never lower a size, a time or `UP`; every preflight's log is kept, committed and listed in section 12; a T6 `fail` in any preflight blocks S until its cause is removed. A repeated estimation build observes only what 15.9 lists. |
| L11 | **Floors in `DM`: `B_S` at least 10 GiB, `E` 1 GiB, `C` 10 GiB, `K` 64 MiB.** | Stricter: they raise the run's need, so the minimum free space for the run grows from about 3–6 GiB to about 30–32 GiB (estimate), close to `D3.0`'s 33.0 GiB. They also keep condition 3 from firing on the spread of a single measurement. |
| L12 | **The margin raised to `4 · drop5(f)` where larger.** | Stricter. |
| L10 | **`PRE` as a label for `PREFLIGHT_DIR`.** | An accounting addition for the preflight only; it is never an area of the run, and it is redacted like the others. |

Not adopted, because they would loosen or risk it: REDUCE's D-3 (deletion of module outputs),
D-4b (hardlinks), D-6 (measuring `L` from self-cases), D-7 (smaller margin) and T-4 (smaller
planned estimates for steps 1–5).

---

### 16.7 What is frozen before S, and what is reviewed

**Before the preflight starts** (because the preflight runs under this text):

- the maintainer's approval of this amendment, including the value of `BUD` (given on
  2026-12-22 at 12:03 UTC);
- this text applied to S2, NOTES and `PRE-RUN.md` (done, 16.4.8), reviewed (16.10) and
  committed to the branch of S;
- `tools/shards.py` (the staged gates, `DM`, the guard, the run's space watch, T1–T6, the
  launcher of the preflight) and `check-supp.sh` (the launcher of an invocation), committed, with
  their SHA-256 printed at the head of the preflight log;
- the process names of the experimenter's tool, recorded in `MEASURED.md` (15.2).

**At S, in the manifest and `MEASURED.md`:** `BUD` = 22,200 s, `DEAD` = 22,800 s, `UP` and
`FRESH` from T5, the factor 1.5, `CEIL`; the kinds and planned estimates of 15.7; every staged
gate's table and `DM`'s table, with `drop5(f)` and the margin per file system; E6; the search
for the space strings; T6's record; the SHA-256 of every driver file tested; every preflight log
(`supplement/preflight/`, T6's included). After S none of the constants of 15.6–15.8 changes
(S2:1061, unchanged).

**Reviewed independently before S** (15.14 as replaced in 16.4.4): the four exceptions; the staged
gate; the space watch and the proof of 16.1.5 with A-fast; the launcher and T6; the scaled
boundary table; and that the forbidden list of 15.9 is unchanged. Recommended: the review of the staged gate and of T6 is done **before the preflight**,
since they act during it.

---

### 16.8 What still cannot be done here, and the minimum environment

**Not possible in the drafting environment** (as of 2026-12-22) (PRE 4, REDUCE 3):

- no driver files exist yet (PRE 3, item 2), so neither the gates nor T1–T6 can run;
- no build may be made here, and the shared free space (about 1 GB, moving) is far below
  `D3.0`'s 33.0 GiB, and below even the fixed terms (about 2.3 GiB);
- background tasks are stopped at two hours, so T6 cannot pass here by construction, and use is
  not exclusive;
- the scratch area may be cleared, so a durable `RUN_DIR` is not available;
- B1–B5, `UP`, and whether 4 CPUs and about 15 GiB of memory suffice, stay unmeasured; the
  per-block grid time stays unmeasurable before S.

**Minimum environment for the preflight and the run** (the maintainer's own machine; no paid
service; no external environment):

- one local `ext4` or `xfs` file system (E7), with no quota (E6), with
  about **33.0 GiB free to begin the preflight** (`D3.0`), and `DM`'s `required` for the run,
  estimated at **about 30–32 GiB** (the floors 10 GiB for `B_S`, 2 × 1 GiB for `E`, 10 GiB for `C`, the rest from REDUCE 1.3's estimates, plus
  the margin; an estimate until `DM`); plan headroom above it (L2);
- a plain terminal or a service manager on that machine from which the operator starts the
  launcher, outside the experimenter's tool, with **no external stop at or before 22,920 s**
  (`DEAD` + 120 s) and no stop at the end of a terminal or login session, shown by T6;
- exclusive use for up to 60 h of invocation time (the unchanged ceiling), in invocations of up
  to about 6 h 20 min; no other heavy work; suspend disabled (a suspend over 60 s relabels an end
  as a stop after a result was seen);
- `TMPDIR` on `ext4` or `xfs` (E7): where `/tmp` is `tmpfs`, `TMPDIR` is set, for the preflight
  and every invocation, to a directory on such a file system, and recorded as the `TMP` area;
- Lean 4.36.0 and Lake for T, `python3`, a C compiler, `git`, `gh`; kernel-log access (or OOM
  kills are `error`); both clocks;
- the same machine for the preflight and the run (14.9), and `RUN_DIR` on durable storage.

---

### 16.9 Checklist for an independent reviewer

Change A (staged disk gate)

- [ ] A1–A5 apply the rule of 15.8 with the margin `max(1 GiB, ⌈0.25 · need(f)⌉)` on the total
      `need(f)` (S2:703–704), raised to `4 · drop5(f)` where larger; each gate counts the items
      of the step it admits (including `PRE` writes and `Q`) at S2's planned upper values, and
      only later steps' items at 0.
- [ ] No staged gate's values enter the run; the run's checks 2 and 3 use `DM` only (S2:924–925).
- [ ] `DM` (renamed from S2's D4) has no item at 0 and no planned value other than the `B_S`
      floor of 10 GiB; each value is the largest over every preflight; a short `DM` ends the
      preflight with status 4.
- [ ] The guard sends `SIGTERM` within 5 s of a sample below the admitting gate's margin (then
      `SIGKILL` after 30 s), and its judgement uses only `avail` samples and the exit status,
      never a build's messages.
- [ ] `ENOSPC` in a shard stays an `error`, never an interruption, pause or retry (A3; S2:529–534).
- [ ] A space-suspect shard (watch every 5 s, `iavail` floor, overgrowth, space strings) is
      always `error`, never `ok` through 14.4's exceptions (S1:162–163) or 6.3, and never an
      OOM retry; the proof of 16.1.5 holds, and A-fast is acceptable as disclosed.
- [ ] E6 refuses quota and discloses `unknown`; E7 allows only `ext4` and `xfs`; E8 adds the
      tools' own full-disk strings and `error code: 28`; `RUN_DIR/stderr/` is read only for the
      space strings before `complete` (15.5) and is redacted per 15.9 when copied.
- [ ] `DM` floors `E`, `C` and `K` at S2's planned values; condition 3 fires on a total excess
      of at least half the margin, and the proof does not rest on it; the margin is at least
      `2 · wmax` and `4 · drop5`; the start refusal from the experimenter's tool is status 5.
- [ ] The gates decide only whether an allowed step is made; 15.9's forbidden list (S2:794–808)
      and the estimation build's observation list (S2:822–835) are unchanged.
- [ ] `tools/shards.py` is committed and hashed before the preflight; `DM` is recomputed by the
      file of S if it differs.
- [ ] L1, L2, L9–L12 are acceptable as stated.

Change B (longer window)

- [ ] The start test, `est_max`, `need_max`, the factor 1.5 and the decision order of 15.7 are
      unchanged; only `BUD` and `DEAD` change, before S.
- [ ] `DEAD` = `BUD` + 600 s rests on no external stop, and T6 tests it in real time on the
      machine of S, judged on `CLOCK_BOOTTIME`; T6 is stopped on any early end of the preflight,
      keeps its records outside `work/`, and creates, posts and pushes nothing.
- [ ] The launcher is started by the operator from a plain terminal or service manager, never
      from the experimenter's tool (not even with `setsid`), and refuses when its parents
      include the tool.
- [ ] If `UP > 600 s` or the `build` kind's estimate gives `⌈1.5 · P⌉ > FRESH`, `BUD` is not
      extended, and the run ends `ended-infeasible` as written (16.2.2).
- [ ] The launcher restores 8.1's "detached" and "never as a background task" for every
      invocation and for the preflight.
- [ ] A lost invocation is `cause=lost`, feeds only `S`, and gives `signal` when it alone blocks.
- [ ] Every row of B5's boundary table is correct, and each row of S2's table has a counterpart.
- [ ] The new exception is listed in S2's header (16.4.1), 15.12 (16.4.2), 15.13 (16.4.3), 15.14 (16.4.4)
      and NOTES:105–106 and 125–126 (16.4.5).
- [ ] L3–L8 are acceptable as stated.

Both

- [ ] Every condition of 16.5 is unchanged, and the only effect on rows is how many are
      decided, never how.
- [ ] Nothing is deleted beyond S2's list (S2:1125–1132); no billing, no external environment,
      no protection change.
- [ ] The formal run stays held until the environment of 16.8 exists.
- [ ] The outcome is recorded in section 13, and this amendment is listed in section 12.

### 16.10 Still to be checked by the independent review (15.14) before the commit

The draft of this amendment was reviewed independently on 2026-12-22 ("accept after fixes",
then two re-reviews that found no new loosening); those fixes are in the text. The review of
15.14, of S1, S2 and S3 together, is still owed before S, and also before the preflight for the
parts that act during it. Before the commit of the applied texts, it must check at least:

- [ ] **Faithful application.** Each replacement of 16.1.2, 16.2.3 and 16.4 appears in
      `AMENDMENT-S2.md`, `AMENDMENT-S2-NOTES.md` and `PRE-RUN.md` exactly once, at the place
      named, with nothing else changed, apart from 16.4.8.
- [ ] **No criterion changed.** No file outside `supplement/` changed; `PREREGISTRATION.md`, the
      registered `results/` and every recorded result are unchanged; 16.5 holds row by row.
- [ ] **The four exceptions** (16.4.1), and that the budget `BUD` is limited as written (16.2).
- [ ] **The staged gate** (A1–A5): each gate counts its own step at S2's former planned upper
      values; `DM` is binding with its floors; the guard sends `SIGTERM` within 5 s of a low
      sample.
- [ ] **The space watch and the proof of 16.1.5**, with A-fast and E6–E8; that a false alarm
      can only make a row incomplete.
- [ ] **The launcher and T6** (B2, B7): started by the operator outside the experimenter's tool,
      refusal with status 5, pass on `CLOCK_BOOTTIME`, nothing posted or pushed.
- [ ] **The boundary table** (B5), row by row, with the measured `UP` once known (T1).
- [ ] **Consistency**: no remaining text in S2, NOTES or PRE still asks for 73 GiB before any
      build, cites the old `BUD` of 100 min as binding, or calls the measured table "D4"
      outside the record of 15.15.
- [ ] The outcome is recorded in section 13, and this amendment is listed in section 12.
