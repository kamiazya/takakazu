## 14. Amendment S1 (2026-12-21, before S, before any run): split execution and resumption

Status: **draft, written before S and before any run of this supplement.** Revised after an
independent review ("fix first"; 14.12). It is to be reviewed again before S and listed in
sections 12 and 13 with the outcome. It is part of this file, so its text is in S and hashed in
`supplement/MANIFEST.sha256`.

**One rule is not settled here.** Whether a run may span several invocations and stay
registered changes an existing rule of section 8.1. It is put to the maintainer as two options
in 14.10, marked «PENDING maintainer». Until the maintainer chooses, 14.1–14.9 describe the
mechanism under option (R). Under option (K) the same mechanism is used for bookkeeping only.

**Reason.** The run was planned at about 15 h wall time (section 11). The registered trial lost
runs 1 and 2 to stops (`results/summary.txt`). Run 1 was a background task of the
experimenter's tool, which stops such a task after two hours. Run 2 was stopped by the
experimenter. Run 3, which finished, is supplementary. A single uninterrupted run of that length
cannot be relied on, and 14.7 shows that the run may be much longer than 15 h.

**What it does not change.** No prediction, falsifier, control, check, must-fail column, stop
rule, count, first cell, row, or definition of "caught" or "incomplete" in sections 0–13
changes. The order of section 7 is kept. A cell is checked by the same code whether the run is
split or not. Where this amendment and an earlier section differ on run discipline, the stricter
of the two applies, except for the rule of 14.10, which is the maintainer's decision.

### 14.1 Terms

- **Shard**: the unit of work. Every step of section 7 from step 1 on is made of shards. A shard
  has either one verified result file (14.4) or none.
- **Invocation**: one start of `check-supp.sh`. It holds the run lock (14.5) from its start to
  its end. It runs shards in the order of 14.2 until all are done or its time budget (14.7) is
  reached.
- **Run**: every invocation that uses one run manifest (14.3). The run begins when the first
  invocation writes its manifest, immediately before step 1 (section 8.1).
- **Run directory** `RUN_DIR`: an absolute path **outside the git checkout**. It holds the
  manifest, the lock file, the shard results, the ledger, the invocation logs, `run.pid`,
  `stops.md`, the generated copies (14.2, step 3) and the scratch directory
  `SCRATCH = RUN_DIR/scratch`. `SCRATCH` cannot be set elsewhere. `RUN_DIR` is outside the
  checkout so that `git status` stays clean between invocations. After the run, it is copied
  unchanged, except `scratch/`, into `supplement/results/run-<run id>/` by a later commit.

### 14.2 The shards, with deterministic IDs

A shard ID is `<step>.<path>.<part>`. The list is printed by `supplement/tools/shards.py plan`
from constants of the committed files only: the oracle's `POLICIES`, `D_LISTS` and `R_KINDS`,
and the path order of section 7. Its order is the run order. An invocation always runs the first
expected shard of the list that has no final result, and never a later one before it.

| Step | Shard IDs | Number |
| --- | --- | --- |
| 1 | `1.oracle.check` (hash, tamper control, self-test) | 1 |
| 2 | `2.build.T`, `2.build.packages` (module `.olean` files only) | 2 |
| 3 | `3.mutate.all`; `3.elab.<copy>` for `M2c M4c M10c M11c SV RC1 RC2 RC3 RC4 RC5` | 11 |
| 4 | `4.refs.all` (both tools), `4.libs.all`, `4.gate.all` (6.3) | 3 |
| 5 | `5.axioms.T`, `5.control.sorry`, `5.control.axiom` (each control runs the registered `axiomsOf` check and the module-wide check of 6.2 on the same scratch copy) | 3 |
| 6 | `6.oracle.range` (14.6); `6.build.pz`; `6.pz.grid.b00` … `6.pz.grid.b31`; `6.pz.subset` | 35 |
| 7 | for each path `p` in the order `SV M1 M6 M13 M2c M4c M10c M11c`: `7.p.build`, `7.p.grid.b00` … `7.p.grid.b31`, `7.p.subset` | at most 8 × 34 = 272 |
| 8 | `8.repeat.pz`, `8.repeat.SV` (14.6) | 2 |

That gives at most **329** shards.

- A grid shard `b<NN>` is the block of one policy: the cells `NN · 19,926 ≤ i < (NN + 1) ·
  19,926`. Here 19,926 = 3,321 · 6 (`D`-lists × `R` kinds), and 32 · 19,926 = 637,632.
- `pz` is the product and the zero copy run together, as in step 6, so that `pathsDisagreeOn`
  is decided per cell.

**The generated copies (step 3).** The files that `mutate_supp.py` writes, `supplement/Mutants/
{M2c,M4c,M10c,M11c,SV,RC1,RC2,RC3,RC4,RC5}.lean`, are **committed in S**. They are generated
before S by the committed `mutate_supp.py`, and they are covered by `MANIFEST.sha256`.
Generating them is not an elaboration, so section 8.2 allows it.

- Shard `3.mutate.all` runs `mutate_supp.py` into `RUN_DIR/generated/`, not into the checkout.
  It records each hunk's match count and each output's SHA-256, and compares every output byte
  for byte with the committed file.
- A copy whose output differs from the committed file is "invalid" (section 4), and its row is
  incomplete. The committed file is never overwritten.
- The elaboration and every later step use the committed files, so the checkout stays clean.

**The expected set** of shards is a function of verified results only, fixed now:

- `7.p.*` is expected exactly when `3.elab.p` records "elaborates" (for M1, M6 and M13: when the
  registered elaboration table records it). Otherwise `7.p.*` must be absent, and `p` is
  reported as "not elaborated", as section 4 says.
- For a path under the stop rule of section 5, `7.p.grid.bNN` is expected for every `NN` up to
  and including the first shard whose result records a stop. The later grid shards of `p` must
  be absent. If no shard records a stop, all 32 are expected. SV and `pz` expect all 32.
- A shard with an `error` result (14.4) ends its path. The later grid shards and the subset of
  that path must be absent, and the path's rows are incomplete.
- Every other shard of the table is always expected.

### 14.3 The run manifest

The first invocation writes `RUN_DIR/manifest.json` once, before step 1, and never rewrites it.
It records:

- the run ID, `<S abbreviated to 12 hex digits>-<UTC start, YYYYMMDDTHHMMSSZ>`, and the absolute
  paths of `RUN_DIR` and `SCRATCH`;
- S (`git rev-parse HEAD`) and its tree; T's commit and tree;
- the SHA-256 of `supplement/MANIFEST.sha256`, and the SHA-256 of every file that the run
  executes or reads:
  - the oracle and `Copy/Path.lean`;
  - the registered `Mutants/M1.lean` … `M14.lean`, and the committed generated copies
    `supplement/Mutants/*.lean` (14.2). In this amendment, `Mutants/*.lean` means both sets;
  - `check-supp.sh`, `tools/shards.py`, `tools/oracle_range.py`, `tools/compare_supp.py` and
    `tools/mutate_supp.py`;
  - both `tools/Inspect.lean`, `tools/Parse.lean`, `GateControl.lean` and
    `supplement/Main/*.lean`;
  - both `lakefile.toml.in`;
  - and the registered subset hash `936b2e30…bad4`;
- the versions of `lean`, `lake`, `python3` and the C compiler used by Lake, and the values of
  `WORKERS` and `LEAN_NUM_THREADS`;
- the full shard list of 14.2, with its SHA-256;
- the time budget of 14.7.

**Executables.** An executable's SHA-256 is not known before its build shard. It is recorded in
that shard's result (`6.build.pz`, `7.p.build`), not in the manifest. Every later shard that
runs the executable records the same hash in its input.

**Publication.** Before step 1, the operator posts the run ID and the manifest's SHA-256 as a
comment on the pull request that carries S. A run directory whose manifest hash was not posted
there before its first shard result is supplementary.

### 14.4 Shard results, written atomically

A shard's result is `RUN_DIR/shards/<shard id>.json`, a JSON object with two members, `body` and
`sha256`.

`body` holds:

- the shard ID and the manifest's SHA-256;
- a `status`, `ok` or `error`;
- the shard's inputs:
  - its cell range;
  - the SHA-256 of the executables and tools;
  - for a grid shard under the stop rule, `observed`: the checks of the column already failed in
    the earlier shards of its path;
  - `prev`: the content hash of the previous grid shard of the same path, or `null` for `b00`;
  - `warm`: the number of earlier grid shards of the same path that the same harness processes
    ran in this invocation;
- its outputs. For a grid shard with `ok`:
  - the `Tally` summary of `compare.py` for each path;
  - the S3 counts of section 3;
  - `pathsDisagreeOn` for `pz`;
  - the first cell of each failing check;
  - the cell at which the registered rule of Amendment 3, item 2 would stop;
  - `stoppedAt`.

  For `error`: the failing command, its exit status or signal, and the last 50 lines of its
  standard error.

Wall times are **not** in `body`. `sha256` is the SHA-256 of `body` serialized as canonical JSON:
sorted keys, separators `,` and `:`, UTF-8, no trailing newline. When the seal of 14.11 is used,
the file also has `ct_sha256`, the SHA-256 of the ciphertext.

**Error results.** A child process of the shard (harness, oracle, `lean`, `lake`, `python3`) can
end abnormally while the invocation's driver is alive. Examples are a non-zero exit, a signal, or
the `RuntimeError` that `compare.py`'s `Worker.take` raises on a harness failure. Such an ending
is an **outcome**, not an interruption.

- The driver writes it as a result with `status: error`, by the procedure below. That result
  verifies and is never recomputed.
- The row that rests on the shard is incomplete.
- Exception: the expected non-zero exits of section 6.3, and a build that fails in step 3, are
  outcomes already defined there. They are recorded with `ok` and their outcome, as registered.

Only an end of the driver itself, by a signal to the invocation or the loss of the machine, is an
**interruption** (14.5).

**Out-of-memory kills.** One exception to the rule above, fixed now: the death of a child counts
as an interruption, and is retried, only when **both** of these hold:

- the kernel log (`journalctl -k`, or `dmesg` where there is no journal) has an OOM kill line
  naming that child's PID, timed during the shard;
- the ledger has fewer than two `interrupted-oom` lines for that shard ID, so this is its first or
  second OOM kill.

The driver then deletes the shard's partial output **unread**, and appends
`interrupted-oom <shard id> <pid>` with the kernel line quoted. It does not run the shard again in
the same invocation. It ends with `paused`, and a later invocation recomputes the shard.

- A **third** OOM kill of the same shard is a permanent `error` result.
- A signal sent by hand, or any death without a matching kernel line, is still `error`.

**Writing a result.** A result is written as follows, and in no other way:

1. append a `start` line for the shard to the ledger (below), and `fsync` the ledger;
2. write the result to `RUN_DIR/shards/.<shard id>.tmp.<pid>`, in the same directory;
3. `flush` and `fsync` the temporary file;
4. `rename` it to `<shard id>.json`, then `fsync` the directory `RUN_DIR/shards`;
5. append a `done <shard id> <sha256> [<ct_sha256>]` line, and `fsync` the ledger;
6. publish the new chain head by the channel chosen in 14.4a, and append `posted <n> <h>`. If the
   push or post fails, the invocation runs no further shard and ends with `paused`.

**The ledger** `RUN_DIR/ledger` is append-only and hash-chained.

- Each line is `<n> <h> <UTC time> <event> <fields…>`. Here `n` is the line number, and
  `h = SHA-256(h of line n−1 ‖ the rest of line n)`. Line 0's previous hash is the manifest's
  SHA-256.
- The events are `invocation-start`, `start`, `done`, `interrupted`, `paused`, `invocation-end`,
  `interrupted-oom`, `posted`, `refused` (retryable only, 14.5) and `void`.
- **The head is published after every shard** (step 6 above), by the channel of 14.4a. The
  published text is `<run id> <n> <h>`. "Posted" in this amendment means published by that
  channel.
- **Where the hashes come from.** The driver never takes the manifest hash or the last posted
  head from `RUN_DIR`. The operator passes them as arguments: `--manifest-sha256 <hash>` and
  `--posted-head <n>:<h>`, copied from the channel of 14.4a. The driver checks the manifest and
  the ledger against them. At `complete`, a third party (the reviewer) checks every posted value
  against that channel, and checks that the ledger passes through each of them.
- **What the chain does not protect.** Anyone with write access to `RUN_DIR` can recompute a hash
  chain. So only the part of the ledger up to the last posted head is protected.
  - A killed invocation that did not post leaves an unprotected tail. In it, someone could delete
    a result, cut the ledger back to its `start` line, and rebuild the chain, so that the shard is
    recomputed.
  - Posting after every `done` narrows that tail. It holds at most the `start` line of the shard
    in progress, and a `done` line whose post had not yet been made.
  - With the seal of 14.11, a deleted result's outcome was not readable before its deletion, but
    the seal does not stop the deletion itself.
  - This residual exposure is reported with the run.
- An invocation that finds a ledger tail beyond the posted head posts that tail's head before it
  runs any shard. The tail stays labelled "not posted when written" in the report.

#### 14.4a «PENDING maintainer»: where the chain heads are published

No comment is posted automatically per shard on the pull request. That would be about 330
notifications, and an automated public write needs the maintainer's approval. The maintainer
chooses one of two channels before S. Under either one, a failed push or post pauses the run
(step 6 of 14.4).

- **(P1) A ledger branch.**
  - The branch is `run-ledger/<run id>` in the repository that carries S. The maintainer sets a
    protection on it that forbids force-push and deletion.
  - After each shard, the driver commits the ledger as one commit and pushes it. GitHub's record
    of pushes gives each commit a server-side time, and a push to such a branch sends no
    notifications.
  - The commits are made in a separate clone under `RUN_DIR/ledger-git/`, never in the run's
    checkout, which stays at S and clean.
  - Only the start head and the end head of each invocation are posted to the pull request, by
    the operator. That is two comments per invocation.
  - The manifest's SHA-256 is in the branch's first commit, and is also posted as 14.3 says.
- **(P2) A dedicated issue**, if force-push cannot be forbidden on the branch. Each head is posted
  as a comment on an issue opened for this run only, which is linked from the pull request. The
  issue's subscribers are the only people notified. The start and end heads of each invocation
  are still posted to the pull request.

Under (P1) the third party at `complete` compares the branch's history and push times with the
ledger. Under (P2) it compares the issue's comments with the ledger.

**Verification.** A result **verifies** when all of these hold:

- it parses, and its `sha256` equals the hash of its `body`;
- its shard ID equals its file name and is in the manifest;
- its manifest hash equals the manifest's and the `--manifest-sha256` argument;
- when sealed, the SHA-256 of its ciphertext equals its `ct_sha256` and the `done` line's (the
  plain-text `sha256` cannot be checked without the key, and is checked only after decryption,
  at `complete`);
- its tool and executable hashes equal those recorded earlier in the run;
- for a grid shard, its `prev` equals the hash of the verified result of the previous grid shard
  of its path.

### 14.5 Start of an invocation, resumption, and interrupted shards

**Lock.** An invocation first opens `RUN_DIR/lock` and takes an exclusive, non-blocking `flock`
on it. It keeps the lock until it exits. `shards.py init` takes the same lock on the parent
directory of the run directories. If the lock is not acquired, the invocation prints "another
invocation holds the run" and exits with status 3. It reads and writes nothing else, so a second
start cannot compute a shard twice or delete another invocation's temporary file.

Then, before any shard, it checks the following, in order.

**Void.** Any of these voids the run (14.9). The driver appends `void` with the reason, prints
the chain head, and runs nothing:

- the manifest is missing, does not parse, or its hash differs from `--manifest-sha256`;
- the ledger chain does not verify, or does not pass through the `--posted-head` given;
- HEAD, the tree, `MANIFEST.sha256`'s hash, a tool hash, a version, `WORKERS` or
  `LEAN_NUM_THREADS` differs from the manifest;
- a file under `research/assurance-policy/` is changed, added or removed, other than the
  untracked `lakefile.toml` and `supplement/lakefile.toml`, each byte-equal to its `.in`
  template;
- a shard has a `done` line in the ledger but no final file, or a final file that does not
  verify, or a final file whose hash differs from its `done` line. This includes a verified
  shard that was deleted: it is **never** recomputed;
- a final file exists with no `done` line and does not verify.

**Retryable refusal.** Any of these is a refusal and not a run event. The driver appends
`refused` with the reason, changes nothing else, and may be started again once the cause is
removed:

- the lock is held (without writing to the ledger, as above);
- the free disk space is below the bound of 14.8;
- T's worktree is missing, not at T, or not clean (section 7, step 0);
- a required program is missing from `PATH`.

**Resumption.** When none of these applies, the invocation:

1. deletes everything under `SCRATCH`: chunks and scratch copies left by an earlier invocation.
   `SCRATCH` lies inside `RUN_DIR`, so this cannot reach another directory;
2. handles every temporary file `.<id>.tmp.*`, which is the mark of an **interrupted shard** (no
   final rename). It is deleted **without being read**, and an `interrupted <id>` line is
   appended;
3. treats a `start` line with no final file and no `done` line as an interrupted shard as well,
   and appends `interrupted <id>`;
4. verifies a final file that has no `done` line (an end between steps 4 and 5 of 14.4). If it
   verifies, it appends `done … recovered`; if not, the run is void, as above;
5. runs, in the order of 14.2, every expected shard that has no final result. A shard with a
   final result, whether `ok` or `error`, is **skipped** and never recomputed. The repeats of
   `8.repeat.*` write elsewhere (14.6).

An interrupted shard is recomputed from its start, and no part of its work is reused. A build
shard is recomputed by Lake, which may reuse existing build products. Its result must record the
same executable SHA-256 as any earlier verified result for that executable. If it does not, the
run is void.

**Outputs during the run.** An invocation prints and logs only shard IDs, `ok`/`error`/
`interrupted`, wall times and progress counts. The outcome of a check is written only into
shard results. Section 14.11 states what guards this.

A stop of an invocation by the operator still needs the record of section 8.1, in
`RUN_DIR/stops.md`.

### 14.6 Completeness and reproducibility, before any row

Before step 8 prints any row, `shards.py complete` checks the following, and prints each line:

- every expected shard of 14.2 has exactly one verified final result;
- there is no final result whose ID is outside the expected set (an extra), and no temporary
  file;
- the ledger chain verifies from the manifest to its end, and its head equals or extends the
  last posted head;
- every `done` line carries the hash of the final file of its ID, and no ID has two `done`
  lines;
- the grid shards of each path cover the cells `0 ≤ i < 637,632` (or up to its stop) exactly
  once, in order. The `prev` chain must be unbroken, and each cell's coordinates must be aligned,
  as `check_cell`'s `ALIGN` check requires;
- for each grid shard of a path under the stop rule:
  - its `observed` equals the union of the column's failing checks over the earlier grid shards
    of its path;
  - it records a stop exactly when its `observed` together with its own failures first covers
    the whole column, and at the first such cell;
  - no earlier shard's cumulative set covers the column;
  - its registered-rule stop cell is the least first-failing cell of a column check over the
    shards so far, or "none yet";
- the hashes recorded in all results equal the manifest's and the build shards';
- when sealed: after the maintainer decrypts, each plain-text body hashes to its `sha256`;
- every `interrupted-oom` line quotes a kernel OOM line for the PID it names, and no shard has
  more than two.

Three controls, fixed now:

- **`6.oracle.range`**, before any grid shard. `tools/oracle_range.py` produces oracle lines by
  importing the unchanged `oracle/policy_oracle.py` and calling its `line`. Its lines for block
  `b00` must be byte-equal to the first 19,926 lines of `policy_oracle.py grid`. If not, no grid
  shard is run, and every grid row is incomplete.
- **`8.repeat.pz`**, after the last grid shard: a test of a cold cache against a warm one.
  - The harness reuses strict results within a worker across policies (`chunks_for` in
    `tools/compare.py`). So a block computed after others in the same processes (`warm` > 0) may
    differ from one computed in fresh processes, if that cache is not pure.
  - The repeated block is `b31`, if its original has `warm` > 0. Otherwise it is the
    highest-numbered `pz` block whose original has `warm` > 0. If no `pz` block has
    `warm` > 0, the control is "not met", and the reason is printed.
  - The block is computed again in a new invocation's fresh processes, cold, into
    `RUN_DIR/repeat/`. Its `body` must equal the original's in every member except `warm`.
- **`8.repeat.SV`**: the same for SV, whose harness is the zero copy with the SV hunk.

A difference in a repeat is reported as "nondeterministic", and every row that rests on a grid
shard is then incomplete. A repeat replaces nothing. A repeat control that is "not met" makes
the reproducibility row incomplete.

**Failures and merges.** If any line of the completeness check fails, every row that rests on a
missing, extra, inconsistent or unverified shard is **incomplete**. There is no "partly held".
The rows are then computed only from verified results, by the script of section 7, step 8,
with merges fixed now:

- cell counts and failing counts are sums;
- a first failing cell is the least index over shards;
- cell lists are concatenated in shard order.

### 14.7 Time budget of an invocation, and the estimate of the run

**Budget.**

- Each invocation has a budget of **100 minutes** of wall time from its start. It starts a shard
  only if the elapsed time plus 1.5 times that shard kind's estimate fits within the budget.
- The estimate is the largest wall time of a verified shard of the same kind in the ledger, or
  else the planned value below.
- When no shard fits, the invocation ends with status 0 and appends `paused`.
- The harness and oracle processes of an invocation are kept across its grid shards of one path,
  so that a harness keeps its cache. Their prefetch (`Worker`'s three chunks ahead) may cross
  into the next shard of the same path that this invocation will run, and never further.
- Every invocation is recorded in the ledger with its start, its end, its PID and its exit
  status. Each writes its own log, `RUN_DIR/logs/inv-<n>-<UTC start>.log`.

**What run 3 shows** (`results/check-59c8a22.log`):

- **Step 9** (product and zero copy, two harness processes each) ran from 02:19:41 to 06:18:25,
  that is 14,324 s. That time includes the two subsets (about a minute each, section 11). That
  leaves about 14,200 s for 32 blocks, or **7.4 min per `pz` block**. This is about 44.5 ms per
  harness cell per process.
- **Step 10** (one path at a time, four processes) ran from 06:18:25 to 08:27:56, that is
  7,771 s. It covered about 200,652 compared cells over ten mutants, plus ten subsets.
  - That is about 36 ms of wall time per compared cell. Four processes at step 9's rate would
    give about 11.1 ms, three times less.
  - The cause is not known from the log. Candidates are the cells computed ahead of each stop
    and never compared, the cold caches of blocks 0–2, the start of 20 processes, and an oracle
    or a comparison that does not keep up with four processes.
  - So the time of a single-path block lies between **3.7 min** (step 9's rate) and **about 12
    min** (step 10's rate, 19,926 × 36 ms), and the committed files cannot narrow it.
- **Not known at all:** the cost of a cold cache at the start of each invocation, the time to
  build T from nothing, and the time to build the new modules.

| Shard kind | Planned estimate (until a verified shard replaces it) |
| --- | --- |
| `6.pz.grid.bNN` | 7.4 min |
| `7.p.grid.bNN` | 12 min (the higher value) |
| `*.subset` | 1 min |
| each shard of steps 1–5 | 10 min (not measured per shard) |
| `*.build` | 30 min (not measured) |

**Estimated run time** (A at 3.7 min per single-path block, B at 12 min; "worst" means that
every path under the stop rule runs every block):

| Part | A planned | B planned | B worst |
| --- | --- | --- | --- |
| steps 1–5 | 0.5–1 h | 1 h | 1 h + an unmeasured build of T |
| step 6: 32 × 7.4 min + subset | 4.0 h | 4.0 h | 4.0 h |
| SV: 32 blocks + subset | 2.0 h | 6.4 h | 6.4 h |
| M1, M6, M13: stops predicted in blocks 2, 2, 5, so 12 shards | 0.75 h | 2.4 h | 96 blocks: 19.2 h |
| M2c, M4c, M10c, M11c: 128 blocks | 7.9 h | 25.6 h | 25.6 h |
| subsets of step 7 and the two repeats | 0.5 h | 0.6 h | 0.6 h |
| **total** | **about 16 h** | **about 40 h** | **about 57 h** |

**The estimate may exceed the roughly 15 h that was approved.** On the committed evidence it
lies between about 16 h and about 40 h planned, and up to about 57 h in the worst case, without
the cold-cache cost of each resume.

- In process-hours: about 60 (A), about 150 (B planned) and about 220 (B worst), against the 58
  and 80 of section 11.
- In invocations of about 80 usable minutes: about 12 (A), 30 (B) and 43 (B worst).
- The first verified single-path shard shows which end applies, and the maintainer is told its
  wall time. That report contains only wall times, no outcome.
  - **Fixed now:** after that report the maintainer has exactly two choices, to continue or to
    stop. Nothing else may change, for example the paths, their order, the stop rule, `WORKERS`
    or the budget.
  - A stop is recorded in `RUN_DIR/stops.md` with the reason, as section 8.1 requires. It is a
    stop after a result was seen, and is reported as one. Every row whose shards were not
    verified by then is incomplete.

**What an interruption loses.** An interrupted grid shard loses up to one shard: 7.4 min, or up
to about 12 min in step 7. An interrupted build shard loses up to its whole time, 30 min or
more, less what Lake keeps.

### 14.8 Disk

Required free space at the start of **every** invocation (a shortage is a retryable refusal,
14.5):

`F = B_T + B_P + B_S + 2·E + C + G + R + 1 GB`

| Term | Meaning | Value |
| --- | --- | --- |
| `B_T`, `B_P`, `E`, `C` | section 8.3 | measured before S (`MEASURED.md`); **not derivable from the committed files** |
| `B_S` | the supplement's module builds (section 8.3, "measured") | measured before S; **not derivable** |
| `2·E` | at most two executables exist at once: both of `pz` in step 6, one in step 7. An executable is kept across invocations until the last shard of its path verifies, and then deleted, so that a rebuild (14.5) is not needed | as `E` |
| `G` | chunks in flight under `SCRATCH`, `4 · X · 19,926 · L` (section 8.3; a one-block shard does not raise it) | with `X = 2`: 0.64 GB at `L` = 4 KB, 1.28 GB at `L` = 8 KB. `L` for the **harness** line is not derivable from the committed files. The oracle's mean of 2,597 B and maximum of 3,489 B are quoted from section 8.3, not from a committed file |
| `R` | the run directory without `SCRATCH` | **R ≤ 60 MB** (see below) |

How `R` is bounded:

- there are at most 331 results (329 shards and two repeats);
- a result's lists of cells hold at most 19,926 indices of at most 8 bytes each, so at most about
  0.16 MB per path and shard;
- 10 paths × 32 shards × 0.16 MB ≈ 51 MB at most;
- the rest is the ledger, the logs (run 3's whole log was 19 KB), the generated copies, and
  `axioms.txt`-like outputs (registered: 102 KB).

Derived from the committed files: the cell counts (oracle constants), the per-cell times (run 3's
log, with the range of 14.7), the result sizes (registered `grid-*.json` ≤ 1,006 B,
`subset-*.json` ≤ 9,323 B, compact lists) and `R`. Not derived: `B_T`, `B_P`, `B_S`, `E`, `C`,
`L`, and the free space of the machine that will run it.

### 14.9 One run, and what voids it

- A run is the set of invocations that use one manifest, written from S and posted as 14.3 says.
  It stays one run only while all of these hold, across all its invocations:
  - there is one manifest, never rewritten;
  - the ledger chain is unbroken and extends every posted head;
  - HEAD is S and the tree is S's;
  - no file under `research/assurance-policy/` is changed, added or removed, other than the two
    `lakefile.toml` copies of 14.5;
  - every tool hash, version, `WORKERS`, `LEAN_NUM_THREADS` and executable hash equals the one
    recorded first;
  - no verified shard is lost or changed.
- **A void ends the run** (the conditions are listed in 14.5).
  - Its verified shards are still reported, with every row that lacks a shard marked
    incomplete. They are never discarded or replaced.
  - A new run, from the same S or a new one, has its own run directory and manifest and is
    **supplementary**.
- A move to another machine does not void the run if every value above is equal. The move is
  recorded in the ledger.
- Which run, or which part of a run, is **registered** depends on 14.10.

### 14.10 «PENDING maintainer»: the registered run when it spans several invocations

Section 8.1 says: "The run is started once, detached from the experimenter's tool and terminal",
and "A stopped run's rows are incomplete, and a restart is a supplementary run." The maintainer
chooses one of two options before S. The chosen one is written here, and the other is struck out.

**(R) Resumable registered run. This changes an existing rule of section 8.1, and needs the
maintainer's approval.**

- The registered run of this supplement is the first run (14.9), however many invocations it
  takes.
- An invocation that ends by pause, signal, crash or operator stop, followed by further
  invocations under the same manifest, is not a restart. Interrupted shards are recomputed
  (14.5).
- Each invocation may be started detached or as a background task of the experimenter's tool,
  within the budget of 14.7.
- The rule rests on the closures listed in 14.12:
  - B1, the lock;
  - B2, no recomputation of a verified shard, with a published, hash-chained ledger;
  - B3, errors as outcomes;
  - B4, the cold-cache repeat.
- What this rule gives up is protection against optional stopping: an operator could stop, look
  at outcomes, and decide whether to continue. 14.11 states how far that is guarded.

**(K) Section 8.1 unchanged.**

- The run is started once, detached, with no time budget (14.7's budget is not applied).
- The registered run is the first invocation **only up to its first interruption**. Its rows are
  computed from the shards verified before that interruption, and every other row is
  incomplete.
- Later invocations under the same manifest are supplementary. They are reported separately,
  under their own heading, and change no registered row.
- The mechanism of 14.2–14.8 still applies, for bookkeeping and for the supplementary
  continuation.

In both options, the paths `supplement/results/run.pid` and `supplement/results/stops.md` of
section 8.1 become `RUN_DIR/run.pid` and `RUN_DIR/stops.md`. "No file is edited between S and
the run" applies to every invocation up to the last shard.

### 14.11 Reading outcomes before completion

That outcomes are not read before `shards.py complete` is **operator discipline**, unless the
following guard is used. The guard is optional, and the maintainer decides whether to use it.

- **A new external dependency.** The seal uses the free tool `age` (no paid service). Whether to
  add it is the maintainer's decision. If it is used:
  - the manifest records its version and its SHA-256;
  - every invocation checks that `age` is on `PATH` with that version, and a missing `age` is a
    retryable refusal.
- **Sealed bodies.** The maintainer gives an `age` public key. `shards.py` writes each result's
  outcome members encrypted to that key. In plain text it keeps only the shard ID, `status`, the
  hashes, `observed`, and whether a stop was recorded.
  - Two hashes are kept. `sha256` is computed over the plain-text body, and can be checked only
    after decryption. `ct_sha256` is computed over the ciphertext, and resumption checks it
    against the file and the ledger without the key (14.4).
  - The operator does not hold the private key. The maintainer decrypts after `complete` has
    passed.
- **Its effect is limited.** On the paths under the stop rule (M1, M6, M13, M2c, M4c, M10c,
  M11c), `observed` and the stop flag stay in plain text, because the next shard needs them. They
  show which checks of a column have failed and in which block, so most outcomes of those paths
  can be read anyway. `ok` versus `error` is plain on every path. What stays hidden is the first
  failing cell, the counts, the cell lists, and the outcomes of `pz` and SV.
- **Without the guard,** the claim "not read before completion" rests on the operator's record
  only, and the report says so.

### 14.12 Changes after review

An independent review ("fix first") asked for the following before S.

- **B1.** There was no guard against two concurrent invocations. An exclusive `flock` on
  `RUN_DIR/lock` is now held for each invocation's life; if it is not acquired, the invocation
  exits (14.5).
- **B2.** A shard with a `done` line but no valid final file now voids the run, instead of being
  recomputed. The ledger is hash-chained, and its head is published (14.4a) after each
  invocation (14.4, 14.5).
- **B3.** An abnormal end of a child process, including `Worker.take`'s `RuntimeError`, is a
  verified `error` result. It is never retried, and its row is incomplete (14.4). The only
  exception is a logged OOM kill (see "OOM" below).
- **B4.** The repeats now recompute a warm block cold (`8.repeat.pz`, `8.repeat.SV`), rather than
  `b00`, which is cold in both runs (14.6).
- **M1.** The generated copies are committed in S, regenerated into `RUN_DIR`, and compared;
  `Mutants/*.lean` is defined (14.2, 14.3).
- **M2.** The estimate now uses both step 9 and step 10 of run 3, gives the range (16–40 h
  planned, up to 57 h), labels the unknowns, and drops the claim that only the repeats add
  process-hours (14.7).
- **M3.** `complete` checks every shard's `observed` and the place of each stop (14.6).
- **Minor.**
  - `SCRATCH` is confined to `RUN_DIR/scratch`.
  - Void conditions and retryable refusals are separated.
  - The subsets are taken out of the 14,324 s.
  - The loss of an interrupted build shard is stated.
- The rule of section 8.1 is left to the maintainer, as (R) or (K) (14.10).

A re-review ("fix first") asked for the following.

- **F1.** The ledger tail after the last posted head is unprotected, and this is now stated. The
  head is posted after every shard. The driver takes the manifest hash and the posted head as
  arguments, and a third party checks them against the pull request at `complete` (14.4, 14.5).
- **F2.** A sealed result has a ciphertext hash, which resumption checks (14.4, 14.11).
- **F3.** After the time report, the only choices are to continue or to stop. A stop is recorded
  as one made after a result was seen, and the rest of the rows are incomplete (14.7).
- **OOM.** A child's death is retried only for a kernel-logged OOM kill of its PID, at most twice
  per shard, with the partial output deleted unread. The third is an `error`, and so is a signal
  sent by hand (14.4).
- **Final review.** There is no automatic comment per shard on the pull request. The channel is
  left to the maintainer, as (P1) a protected ledger branch, or (P2) a dedicated issue (14.4a).
- **`age`.** It is the maintainer's decision. If used, its version and a `PATH` check are in the
  manifest, and its limited effect is stated (14.11).

### 14.13 Files added to section 2

| File | Role |
| --- | --- |
| `tools/shards.py` | `plan` (14.2), `init` (14.3), `next`, `run <id>` (14.4, 14.5), `complete` (14.6), and the optional sealing of 14.11 |
| `tools/oracle_range.py` | prints the unchanged oracle's `line` for a range of cells, by import; it changes no oracle code |
| `Mutants/{M2c,M4c,M10c,M11c,SV,RC1,…,RC5}.lean` | generated before S by `mutate_supp.py` and committed (14.2) |
