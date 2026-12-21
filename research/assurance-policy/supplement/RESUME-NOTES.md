# Notes: what must change to support Amendment S1, and risks

Read from `origin/claude/assurance-policy-design` at `0bde87be`. None of the supplement's run
files exist yet (`check-supp.sh`, `compare_supp.py`, `mutate_supp.py`, supplement
`Inspect.lean`); only `PREREGISTRATION.md`, `tools/predict.py` and `tools/mech.py` are committed
under `supplement/`. So "change" below means "write differently from the registered file it is
copied from". Registered files are not changed.

## Changes, by file

### `tools/compare.py` → `supplement/tools/compare_supp.py`

- `run_grid`: today it streams the whole grid in one call (one `policy_oracle.py grid`
  subprocess from cell 0, one `json.dump` at the end). Needs a **range** form:
  `grid --first a --end b`, checking only cells `a ≤ i < b`, and writing one shard body.
- Oracle source: the oracle has no range mode (`main` in `oracle/policy_oracle.py`: `grid`
  always starts at cell 0) and its hash is fixed, so it cannot gain one. Use a new
  `tools/oracle_range.py` that imports the oracle (as `compare.py` already does, `import
  policy_oracle as O`) and prints `O.line(rules, pi, di, ri)` for the range, run as a separate
  process so the oracle stays concurrent with the comparison (as in step 9 of run 3). Control
  `6.oracle.range` checks it equals the stream.
- `chunks_for(workers)`: today it builds chunks for all 32 policies. Restrict to the shard's
  block(s). The cell order inside a block (worker 0's part, then 1, …) already equals cell
  order, which the stop rule needs.
- `Worker.take`: raises `RuntimeError` on a harness failure. `compare_supp.py` must catch it
  (and any child's non-zero exit or signal) and write an `error` result through the atomic
  writer, not exit without a file (Amendment B3).
- Record `warm` (earlier blocks served by the same processes) in each grid shard body.
- `Worker`: keep processes across shards of one invocation (`serve` takes any `<first> <end>
  <file>`, `Harness/Grid.lean` `run`, so the Lean side needs no change). `Worker.close` removes
  chunk files only on a normal exit; after SIGKILL they remain, hence the scratch wipe at each
  invocation start. Prefetch (`Semaphore(3)`) must not run past the last shard the invocation
  will run.
- Stop rule: `--stop-on` today means "any check of the column" (registered). Add "all observed"
  (section 5) with an input `--observed P0,…` (checks already failed in earlier shards), so a
  shard decides its stop from its own cells plus that set. Also record the registered-rule stop
  cell.
- `Tally`: add the S3 counts (chosen, no record by design, failing) and keep `first`, `count`,
  `p0_cells`, `unreachable`, `not_compared`. Add a `merge` used by step 8 (sums, least first
  index, concatenation in shard order).
- Output: replace `json.dump(result, f, indent=1)` and the final `print` of outcomes with the
  atomic write of 14.4 (canonical body, `sha256`, temp file, `fsync`, `rename`, directory
  `fsync`) and a status-only line (14.5: no outcomes on the console).
- `run_subset`: same atomic writer; for `pz`, run both executables and record their per-cell
  agreement (run 3 compared the zero copy's subset only with the oracle).

### `check.sh` → `supplement/check-supp.sh`

- Becomes a loop: preconditions (section 7 step 0 plus 14.5), `shards.py next`, run the shard,
  repeat until done or out of budget. Today steps are inline and `INCOMPLETE` is a shell array
  in memory, which is lost on a stop; under S1 everything a row needs is in shard results.
- `LOG="$R/check-$COMMIT.log"` with `exec > >(tee "$LOG")`: one log per commit, overwritten by a
  second run. Use `RUN_DIR/logs/inv-<n>-<UTC>.log`.
- `R=results` (inside the checkout) makes `git status` dirty after the first invocation, so the
  clean-tree precondition would refuse every resume. Use `RUN_DIR` outside the checkout.
- `ln -sfn "$T_WORKTREE" t`: harmless (`t` is in `.gitignore`), but must point to the same T on
  every invocation; check it.
- Step 3's loop (`for m in … lake build "$m"`) and step 5's `control()`: wrap each in a shard.
  `control()` does `rm -rf "$dir"` at start and end; on interruption the copy stays, hence the
  scratch wipe.
- Take `flock -n RUN_DIR/lock` (exec a held fd) before anything else; exit 3 if not acquired.
- `SCRATCH` is fixed to `RUN_DIR/scratch` (today `SCRATCH=${SCRATCH:?…}` can be anywhere).
- Take `--manifest-sha256` and `--posted-head n:h` as arguments, never from `RUN_DIR`.
- Publish the chain head after every `done` by the channel of 14.4a, «PENDING maintainer»:
  - (P1): commit the ledger in `RUN_DIR/ledger-git/` and `git push` to `run-ledger/<run id>`;
  - (P2): post with `gh api …/issues/<issue>/comments`.

  Print the start and end heads of each invocation for the operator to post on the PR
  (`trap … EXIT`). If a push or post fails, pause.
- OOM: on a child's death, search `journalctl -k` for an OOM kill of its PID in the shard's time
  window. If found and fewer than two `interrupted-oom` lines exist for the shard, delete the
  partial output unread, log `interrupted-oom` with the kernel line, and pause. Otherwise write
  an `error`.
- `trap` for signals (section 8.1) writes `interrupted` with the shard ID to the ledger.

### New `supplement/tools/shards.py`

- `plan`: the 329-entry list of 14.2, from the oracle's `POLICIES`, `D_LISTS`, `R_KINDS`.
- Ledger: append-only, hash-chained lines; `verify-ledger` checks the chain against the last
  posted head.
- Void vs retryable: void on a manifest/HEAD/tree/tool/version mismatch, a broken chain, or a
  `done` shard without a valid file; refuse (retryable) on lock, disk, T worktree.
- `complete`: also checks `observed` against the union of earlier failures and the place of
  each stop (M3).
- Optional sealing with `age` (14.11): encrypt the outcome members; keep `sha256` (plain text)
  and `ct_sha256` (ciphertext); check `age` on `PATH` and its version against the manifest.
- `init`: writes `manifest.json` once (refuses if one exists for this S under `RUN_ROOT`, unless
  told it is a supplementary run).
- `next`, `run`, `complete`: 14.4–14.6, including the expected set (elaboration, stop shards).

### `mutate_supp.py` (not written yet)

- Must take an output directory (default `RUN_DIR/generated/`) instead of writing
  `supplement/Mutants/` during the run. The copies are generated before S and committed, so
  status stays clean on every resume (review M1).

### `supplement/PREREGISTRATION.md`

- Sections 2 (files), 7 (order: shards, `6.oracle.range`, `8.repeat`), 8.1 (paths, detached,
  restart), 8.3 (add `R`, bound at every invocation) and 11 (invocations) need to refer to
  Amendment S1; section 13 gets the review of S1.

## Risks

- **Precondition vs. `lakefile.toml`.** Section 8.1 requires `git status --porcelain
  research/assurance-policy` to be empty, but `REPRODUCE.md` copies `lakefile.toml.in` to an
  untracked `lakefile.toml` (not in `.gitignore`), and the supplement's lakefile does the same.
  As written, step 0 would refuse. S1 allows exactly those two files, byte-equal to the
  templates; the reviewer should confirm that is acceptable.
- **Optional stopping.** Resumption lets an operator stop, look, and continue. Mitigations in S1:
  outcomes only in shard files, no reading before `complete`, every stop recorded, verified
  shards never recomputed, voided runs still reported. It still relies on the operator's
  discipline; the posted manifest hash guards against choosing among several run directories.
- **Oracle by import.** `O.line` with one `Rules()` across many cells could, in principle,
  depend on cache state; `6.oracle.range` checks only block `b00`. Later blocks are trusted by
  argument, not by test.
- **Cache purity.** `8.repeat.pz` and `8.repeat.SV` test one warm block each against a cold
  recomputation. They need a block with `warm` > 0; if every block of a path happened to be the
  first of its invocation, the control is not met.
- **Nondeterminism.** If a harness or oracle line depends on anything but the cell (cache order,
  hash-map iteration), a recomputed interrupted shard could differ from what it would have been.
  The repeats test one block per path only.
- **Executable rebuilds.** Lake/C builds are expected to be reproducible but this has not been
  checked; a rebuilt executable with a different hash voids the run under S1. Keep executables
  on disk across invocations to avoid needing a rebuild.
- **Time.** Run 3 step 10 gives about 36 ms of wall time per compared cell with four processes,
  against 11.1 ms implied by step 9. The cause is not known. The run may take 16–40 h planned,
  up to about 57 h, above the approved ~15 h. Cold-cache cost per resume is unmeasured.
- **Concurrent starts** are blocked by `flock`. That works only on a local file system;
  `RUN_DIR` on NFS may not honour it. Keep `RUN_DIR` on a local disk.
- **Void by accident.** Under B2, a lost or corrupted shard file voids the run, so a disk fault
  ends the registered run. That is deliberate, and it costs robustness.
- **OOM.** A child killed by the OOM killer is retried at most twice, only with a kernel line for
  its PID. This needs read access to `journalctl -k` or `dmesg` on the run machine (often
  restricted to root or the `adm`/`systemd-journal` group): without it every OOM is an `error`.
  PID reuse could in principle match the wrong process; match the time window too.
- **Unprotected ledger tail.** A hash chain can be recomputed by anyone who can write `RUN_DIR`.
  Only the part up to the last posted head is protected. Posting after every shard leaves at most
  the shard in progress exposed. Publishing needs push access (P1) or `gh api` (P2) from the run
  machine. (P1) protects only if the maintainer forbids force-push and deletion on the branch;
  otherwise use (P2). If a push or post
  fails, the driver pauses.
- **Seal.** With `age`, resumption checks only the ciphertext hash. A body that encrypts
  correctly but is wrong in plain text is found only at `complete`, after decryption. On paths
  under the stop rule, most outcomes stay readable (`observed`, the stop flag).
- **Time report.** After it, the maintainer may only continue or stop. A stop then is a stop
  after a result was seen.
- **Outcome reading.** Without the optional `age` sealing, "not read before completion" is
  operator discipline only. With sealing, `observed`, the stop flag and `ok`/`error` remain
  plain.
- **Section 8.1 option.** (R) changes an existing rule and needs the maintainer; (K) keeps it, but
  then the registered part is only up to the first interruption, which, at 16–57 h, is likely to
  be a small part of the run.
- **`2.build.T` length.** Building T from nothing has not been timed. Lake resumes builds, but a
  single module longer than the budget would never finish within one invocation. An interrupted
  build loses up to its whole time.
- **Disk numbers.** `B_T`, `B_P`, `B_S`, `E`, `C`, harness `L` are not in any committed file; the
  bound cannot be evaluated until `MEASURED.md` exists. This machine (about 357 MB free) cannot
  run it.
- **Moving machines.** Allowed if all hashes and versions match; a different C compiler version
  would void the run.
- **Review.** S1 must be in S and reviewed again before S. The 8.1 rule is presented as
  «PENDING maintainer» options (R) and (K), not settled in the amendment.
