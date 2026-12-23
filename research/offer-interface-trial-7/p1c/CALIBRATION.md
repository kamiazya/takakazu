# P1c calibration record (trial 7)

This is the calibration of `PREREGISTRATION.md` section 7.2. It was run as the committed problem
list says (`PROBLEMS.md`, `PROBLEMS-README.md`, at `ed4efed`), under the readings of
`DECISIONS.md`. Nothing was added to the list. No trial theorem about F, mutant, wrapper copy,
negation, selectivity, identity or soundness row, `specDef`, grid at F or reference was built,
elaborated or run. This record is not a result of the trial (PR:683). The run was on
2026-12-23 (UTC), 07:41 to 08:25.

## 1. Environment

- Lean `v4.36.0` (F's `lean-toolchain`), Lake 5.0.0, no mathlib, no `lake exe cache get`. Python 3.13.18.
  The machine has 4 CPUs, 15 GiB of memory, and about 11.8 GB of free disk at the start.
- Every step ran with `env -i`, `PATH=$HOME/.elan/bin:/usr/bin:/bin`, `LEAN_NUM_THREADS=1`,
  `LC_ALL=C` and `TRIAL_TMPDIR`, through `tools/measure.sh`, one Lean build or elaboration at
  a time.
- **Memory cap.** `systemd-run --user` fails here ("Failed to connect to bus"). The first cold
  build of main ran under `ulimit -v 8388608`, and Lean could not create threads ("failed to
  create thread: Resource temporarily unavailable", `logs/BM-cold.attempt1.log`). That attempt
  was stopped, and its log is kept. Every later step ran in a child cgroup (v1 memory
  controller) with `memory.limit_in_bytes` = 8 GiB. The peak is `memory.max_usage_in_bytes`,
  which includes page cache. No step reached the limit (`failcnt` 0 everywhere). The largest
  cgroup peak was 1970 MB (BM-cold).
- Lake ran its default job parallelism inside the one build, which section 9 does not limit.
- Wall times come from `date +%s.%N`. Peak RSS was sampled each second, so a step shorter than
  1 s shows `wall_s=1.0`, meaning at most about 1 s. The dry run (5) logged its own step times
  and was not under the cgroup.
- Scratch worktrees: `$TRIAL_TMPDIR/main` at `fee578ce…` and `$TRIAL_TMPDIR/F` at `49b2f425…`
  (tree `a335c2fc43b1f85700e091a189f64903436196bf`, as section 3). Both are detached, and
  neither was changed (`part_rebuild.sh` checks `git diff` before and after).

## 2. Builds (PROBLEMS.md 5.1)

| Id | Result | Wall | Peak (cgroup) | Free disk after |
| --- | --- | --- | --- | --- |
| BM-cold attempt 1 | stopped: `ulimit -v` broke thread creation (environment, not main) | 50.4 s | — | 11816 MB |
| BM-cold | rc 0, 249 jobs | 865.0 s | 1970 MB | 11667 MB |
| BM-warm | rc 0, nothing rebuilt | ≤ 1.0 s | 23 MB | 11667 MB |
| BF-cold | **rc 0**, 269 jobs, no error line | 759.5 s | 1888 MB | 11524 MB |
| BF-warm | rc 0, nothing rebuilt | ≤ 1.0 s | 24 MB | 11524 MB |
| BF-part-Range | rc 0, 10 modules rebuilt | 17.2 s | 251 MB | 11524 MB |
| BF-part-Offer | rc 0, 8 modules rebuilt | 16.1 s | 244 MB | 11524 MB |
| BF-part-Select | rc 0, 10 modules rebuilt | 22.2 s | 239 MB | 11524 MB |
| BF-part-Feasible | rc 0, 4 modules rebuilt | 11.1 s | 234 MB | 11524 MB |

F builds (B2's build part, already shown by F's CI; this is a recheck, not an observation of the
trial). Size after the build: `.lake` 117 MB (main) and 130 MB (F), `std/.lake` 11 MB each.

## 3. The problems (PROBLEMS.md 3 and 4)

The files `lean/Cal{R,A,S,K,G,H}.lean` come from `tools/gen.py`. They are deterministic:
regenerating them gave byte-equal files. Their SHA-256 values are in `INPUTS.SHA256SUMS`. They
were elaborated with `lake env lean` in main's built worktree. Wall time per file: R 5.0 s,
A 295.6 s, S 23.2 s, K 30.3 s, G 18.1 s, H 35.3 s. Each file holds each problem 11 times (once
for heartbeats, ten ladder levels). The exit code is 1 for A, S and H, because of the expected
ladder failures.

All 100 problems elaborated under 262144. All 100 have a need: the smallest ladder level that
passed, with every larger level passing too. Every failure below the need was the recursion-depth
message. No problem failed for another reason. Needs: 512 for 64 problems, 1024 for 24,
2048 for 11, 4096 for 1 (H1). The depth grows with the length of the subject strings: L = 512
needs 2048, and L = 1024 needs 4096. The heartbeats are raw counts (`IO.getNumHeartbeats`;
`maxHeartbeats` counts in units of 1000). The ms column is the run under 262144.

| Id | maxRecDepth need | heartbeats (under 262144) | ms | failures below the need |
| --- | --- | --- | --- | --- |
| R1_equal_n1 | 512 | 57788 | 6 | none |
| R1_nested_n1 | 512 | 59624 | 4 | none |
| R1_disjoint_n1 | 512 | 62231 | 3 | none |
| R1_equal_n2 | 512 | 92214 | 7 | none |
| R1_nested_n2 | 512 | 94549 | 6 | none |
| R1_disjoint_n2 | 512 | 91396 | 4 | none |
| R1_equal_n4 | 512 | 157010 | 9 | none |
| R1_nested_n4 | 512 | 160593 | 8 | none |
| R1_disjoint_n4 | 512 | 148668 | 6 | none |
| R1_equal_n8 | 512 | 273523 | 15 | none |
| R1_nested_n8 | 512 | 280140 | 18 | none |
| R1_disjoint_n8 | 512 | 261408 | 14 | none |
| R2_sub_c1 | 512 | 104549 | 10 | none |
| R2_same_c1 | 512 | 104284 | 9 | none |
| R2_sub_c2 | 512 | 161630 | 14 | none |
| R2_same_c2 | 512 | 161431 | 14 | none |
| R2_sub_c4 | 512 | 290765 | 26 | none |
| R2_same_c4 | 512 | 289805 | 25 | none |
| R3_fits | 512 | 48952 | 6 | none |
| R3_neg | 512 | 37107 | 5 | none |
| R4_le | 512 | 104711 | 14 | none |
| R4_neg | 512 | 57993 | 7 | none |
| A1_n1_L125 | 1024 | 5349645 | 462 | maximum recursion depth has been reached |
| A1_n1_L256 | 1024 | 6706007 | 648 | maximum recursion depth has been reached |
| A1_n1_L512 | 2048 | 9196672 | 934 | maximum recursion depth has been reached |
| A1_n3_L125 | 1024 | 5679262 | 700 | maximum recursion depth has been reached |
| A1_n3_L256 | 1024 | 7052844 | 642 | maximum recursion depth has been reached |
| A1_n3_L512 | 2048 | 9544097 | 929 | maximum recursion depth has been reached |
| A1_n6_L125 | 1024 | 6389217 | 726 | maximum recursion depth has been reached |
| A1_n6_L256 | 1024 | 7789132 | 754 | maximum recursion depth has been reached |
| A1_n6_L512 | 2048 | 10281740 | 1022 | maximum recursion depth has been reached |
| A1_n12_L125 | 1024 | 9012648 | 870 | maximum recursion depth has been reached |
| A1_n12_L256 | 1024 | 10466525 | 975 | maximum recursion depth has been reached |
| A1_n12_L512 | 2048 | 12961125 | 1606 | maximum recursion depth has been reached |
| A2_n1_L125 | 1024 | 5310426 | 665 | maximum recursion depth has been reached |
| A2_n1_L256 | 1024 | 6666793 | 780 | maximum recursion depth has been reached |
| A2_n1_L512 | 2048 | 9157937 | 1056 | maximum recursion depth has been reached |
| A2_n3_L125 | 1024 | 5659376 | 581 | maximum recursion depth has been reached |
| A2_n3_L256 | 1024 | 7033079 | 871 | maximum recursion depth has been reached |
| A2_n3_L512 | 2048 | 9524778 | 1090 | maximum recursion depth has been reached |
| A2_n6_L125 | 1024 | 6361126 | 770 | maximum recursion depth has been reached |
| A2_n6_L256 | 1024 | 7761746 | 1034 | maximum recursion depth has been reached |
| A2_n6_L512 | 2048 | 10253778 | 1052 | maximum recursion depth has been reached |
| A2_n12_L125 | 1024 | 8967731 | 1485 | maximum recursion depth has been reached |
| A2_n12_L256 | 1024 | 10421220 | 1286 | maximum recursion depth has been reached |
| A2_n12_L512 | 2048 | 12915728 | 1442 | maximum recursion depth has been reached |
| A3_L125 | 1024 | 5453184 | 539 | maximum recursion depth has been reached |
| A3_L256 | 1024 | 6794978 | 687 | maximum recursion depth has been reached |
| A3_L512 | 2048 | 9283147 | 838 | maximum recursion depth has been reached |
| A4_k3_L125 | 1024 | 6998980 | 1000 | maximum recursion depth has been reached |
| A4_k3_L512 | 2048 | 10917643 | 1132 | maximum recursion depth has been reached |
| A4_k6_L125 | 1024 | 10411046 | 1052 | maximum recursion depth has been reached |
| A4_k6_L512 | 2048 | 14413711 | 1574 | maximum recursion depth has been reached |
| A5_site_L125 | 512 | 297902 | 34 | none |
| A5_required_L125 | 512 | 241251 | 28 | none |
| A5_site_L512 | 512 | 319151 | 35 | none |
| A5_required_L512 | 512 | 262465 | 27 | none |
| A6_m1 | 512 | 285356 | 37 | none |
| A6_m4 | 512 | 366466 | 30 | none |
| A7_L125 | 512 | 199268 | 17 | none |
| A7_L512 | 512 | 215978 | 18 | none |
| S1 | 512 | 43781 | 4 | none |
| S2 | 512 | 64515 | 5 | none |
| S3_n3 | 1024 | 5740577 | 699 | maximum recursion depth has been reached |
| S3_n12 | 1024 | 9176085 | 862 | maximum recursion depth has been reached |
| S4_k3 | 1024 | 7036302 | 650 | maximum recursion depth has been reached |
| K1_c2_l32 | 512 | 584295 | 35 | none |
| K1_c2_l64 | 512 | 1399101 | 74 | none |
| K1_c4_l32 | 512 | 907966 | 45 | none |
| K1_c4_l64 | 512 | 2269982 | 108 | none |
| K1_c8_l32 | 512 | 1553821 | 77 | none |
| K1_c8_l64 | 512 | 4013202 | 234 | none |
| K2_c2_l32 | 512 | 585186 | 30 | none |
| K2_c2_l64 | 512 | 1399369 | 74 | none |
| K2_c4_l32 | 512 | 909221 | 43 | none |
| K2_c4_l64 | 512 | 2270903 | 129 | none |
| K2_c8_l32 | 512 | 1553916 | 72 | none |
| K2_c8_l64 | 512 | 4011625 | 230 | none |
| K3_nodup_c4_l32 | 512 | 794247 | 46 | none |
| K3_dup_c4_l32 | 512 | 794431 | 47 | none |
| K3_nodup_c4_l64 | 512 | 1978349 | 125 | none |
| K3_dup_c4_l64 | 512 | 1982490 | 138 | none |
| K3_nodup_c8_l32 | 512 | 2181119 | 126 | none |
| K3_dup_c8_l32 | 512 | 2181400 | 127 | none |
| K3_nodup_c8_l64 | 512 | 5108100 | 325 | none |
| K3_dup_c8_l64 | 512 | 5116912 | 330 | none |
| K4 | 512 | 16712 | 3 | none |
| K5 | 512 | 814685 | 53 | none |
| K6 | 512 | 745214 | 36 | none |
| G1_label_o3 | 512 | 1268426 | 101 | none |
| G1_exact_o3 | 512 | 1470843 | 97 | none |
| G1_label_o6 | 512 | 2739177 | 254 | none |
| G1_exact_o6 | 512 | 2934696 | 191 | none |
| G2_l2 | 512 | 472869 | 41 | none |
| G2_l4 | 512 | 1324777 | 110 | none |
| G2_l8 | 512 | 4324228 | 372 | none |
| G3_o3 | 512 | 1798442 | 111 | none |
| G3_o6 | 512 | 4106482 | 268 | none |
| H1 | 4096 | 27956327 | 2779 | maximum recursion depth has been reached |
| H2 | 1024 | 15105699 | 897 | maximum recursion depth has been reached |

## 4. The bounds (PR:676-678; DECISIONS.md 6)

The largest needs over the 100 problems all come from H1: maxRecDepth 4096, 27,956,327 heartbeats,
2779 ms.

| Option or limit | Largest need | 4 × need | Bound, rounded up |
| --- | --- | --- | --- |
| `maxRecDepth` | 4096 (H1) | 16384 | **16384** |
| `maxHeartbeats` | 27,956,327 heartbeats (H1) | 111,825,308 heartbeats | **111826** (in units of 1000, so 111,826,000 heartbeats) |
| wall: a mutant build | 22.2 s (BF-part-Select) | 88.8 s | **2 min** |
| wall: a Lean file | 295.6 s (CalA) | 1182.4 s | **20 min** |
| wall: a grid run | 3.035 s (compare, 100,000 cells) | 12.1 s | **1 min** |
| wall: a tool run | 10.2 s (tool E self-test) | 40.8 s | **1 min** |

Not raised to Lean's default or to the placeholders (DECISIONS.md 6). `maxHeartbeats` 111826 is
**below** Lean's default of 200000 and the placeholder of 400000 (section 3). `maxRecDepth`
16384 is above the placeholder of 8192. The bound applies to each command of every trial file
(section 3). A trial declaration that is not like these problems and needs more is a resource
shortage. On the B-own rows that is a refutation (section 5.4, DECISIONS.md 6).

## 5. The dry run (PROBLEMS.md 5.2; `logs/dry-run.log`)

`dry/run.sh` was started with `setsid nohup`. It set its own variables and refused caller
`GIT_*`/`LAKE_*`/`ELAN_*` variables. It sampled disk before each step.

- For N = 1, 1000, 20000 and 100000, the dummy printer (`dry/Dummy.lean`, `Init` only) and
  the dummy reference printed byte-equal outputs (equal SHA-256).
- `compare.py` reported 0 differences on each pair. On each copy with one cell changed, it
  reported exactly 1 DIFF (exit 1).
- Times at 100,000 cells: printer 0.382 s, reference 0.078 s, compare 3.035 s.
- The wall-limit step (5 s limit, `sleep 30`) was killed at 5.004 s and logged as a TIME LIMIT.
- The disk floor set at free space plus 1 MB stopped the step as expected.

The printer reads no declaration of F, so these rates are the harness's only. They do not
include evaluating F's functions on a cell.

## 6. Self-tests (PROBLEMS.md 5.3)

| Tool | Source (blob) | Result |
| --- | --- | --- |
| Tool E | `StmtDiff.lean` `407c536b…`, `selftest.sh` `68298b96…` (`ef8c9b6`); expected file `51c95eae…` (`92b53fd`, SHA-256 `c3327b81…`, as trial 5 recorded) | **pass**, steps 1 to 4 (`logs/selftest-toolE.log`). main with the scratch change at `Select.lean`:1340 built (8 jobs). ENV_A's build was unchanged (0 files) |
| ES | `errset.py` `bd6fc420…`, `mutate.py` `91bc14d9…` (`8c213a9`) | **pass**: exactly the four expected names (`logs/selftest-ES.log`). L6 section of trial 5's log: 54 lines, SHA-256 `2cd74856…` |
| `compare.py` | `ecc81382…` (`ef8c9b6`) | **pass**, `SELFTEST OK`. It has 4 cases, not the 3 that PROBLEMS.md 5.3 says. All 4 passed |
| `twins.py` | `e2f89b89…` | smoke test on trial 4's `OfferTrial/`: 106 guards, 106 twins, rc 0 |
| `imports.py` | `840fe657…` | ran; it feeds BF-part-X (`logs/selftest-imports.log`) |
| `shards.py` | `93f36b60…` | **FAIL** on F's `tests/library/axioms/` (`logs/selftest-shards.log`): "malformed report: 'Evidentc.Ir.U64.toNat_append'' …". Its pattern `'([^']+)'` cannot read a name that contains `'`. 5 of F's 105 shards fail this way, including `Evidentc.Realization.Generate.txt`, a shard of the candidate. A plain count of the reports by `grep` gives 2496, as section 3 says |
| IS, SC, `mutate.py` (F texts) | — | not run in P1c: they need P3 texts (DECISIONS.md 2 and 3) |

Section 7.1 lists no self-test for `shards.py`, which is used unchanged. Section 7.1 also says "A
self-test that fails before registration stops registration; it is fixed and re-reviewed". This
failure is on F's own shards, so B2's use of `shards.py` would fail on a parse error rather than
on an axiom. It is returned to the coordinator. Nothing was changed in the tool.

## 7. Disk and memory sampling

Free disk never fell below 11490 MB (the floor is 350 MB). It was sampled before and after every
step and every 30 s during builds. No step exceeded the memory cap.

## 8. Estimates and the stop rule (PROBLEMS.md 6; PR:807-808)

**Phase M**, by the committed formula:

- 15 library mutant builds, each costed as BF-part of its file: Range × 3 (A1 to A3), Offer × 8
  (A4 to A10 and O8′), Select × 2 (A11, A12), Feasible × 2 (O6, O7). That is
  3×17.2 + 8×16.1 + 2×22.2 + 2×11.1 = **247.0 s**.
- 18 wrapper elaborations, each estimated by "the wall time of the largest calibration file (with
  import)", which is CalA at 295.6 s: **5320.8 s**.
- Total 5567.8 s = 92.8 min. **× 1.5 = 139.2 min, above 60 min.**

**Run 1**, by the committed formula. n is the number of trial files fixed in P3, which is not yet
known:

- BM-warm and BF-warm (1.0 s each);
- the self-tests of 5.3: 14.2 s;
- 2 tool E runs: 20.4 s, costed at one self-test each, an upper value;
- the trial package: 295.6 s × n;
- 19 grid runs at the 100,000-cell rate of printer plus compare (3.417 s): 64.9 s, plus the
  reference once (0.1 s);
- the mutant libraries' rebuilds: 247.0 s.

The total is 348.6 s + 295.6 s × n. For n = 1 that is 10.7 min, × 1.5 = 16.1 min. The bound
× 1.5 ≤ 60 min holds only for n ≤ 6.

**Registrable under section 9? No.** The Phase M estimate × 1.5 (139.2 min) is above 60 minutes,
so under section 9 and PROBLEMS.md 6 the trial is **not registrable** as planned. This is
returned to the maintainer.

*Descriptive only, a reading formed after the measurement and not used above:* CalA's 295.6 s is
429 elaborations, 11 of each of 39 problems. One problem took at most 2.8 s (H1), and the import
of main's `Examples` with the header took about 1.2 s (a harness check). Costing a wrapper that
way would give a Phase M estimate of about 5 min. The committed proxy is the file, and the
verdict on registrability above uses the committed proxy.

## 9. Other points

- `PROBLEMS.md` 5.3 says `compare.py --selftest` has 3 cases; it has 4 (all pass).
- `#cal` was checked once on two trivial examples (`True`, and `False` by `decide`) before the
  groups ran. That check is a harness check, not a problem of the list.
- The heartbeats include the kernel check of each `example` (`Elab.async false`).
- The scratch worktrees under `TRIAL_TMPDIR` are still registered in the repository's worktree
  list (`git worktree list`). They are kept for P3's readiness step and are not committed.
- Logs and outputs: `logs/`, with SHA-256 values in `logs/SHA256SUMS`. Inputs (Lean files, tools,
  dry-run files): `INPUTS.SHA256SUMS`.
