# Reducing the disk and time the supplement's run needs

Study of 2026-12-22, on branch `claude/assurance-policy-design` at `e4bf383` (documents only: no
build, no run, no commit). Paths are relative to `research/assurance-policy/supplement/` unless
they start with `results/`. "S1" is `AMENDMENT-S1.md`, "S2" is `AMENDMENT-S2.md`.

Constraints taken as given (maintainer, 2026-12-22): an `ended-infeasible` end is accepted if T's
fresh build exceeds the window; the formal run waits for a suitable environment; no billing, no
external environment, no deletion of existing artifacts; every decision condition stays (cells,
checks, stop rule of section 5, order of section 7, shard list of 14.2, controls, rows).

Labels used below: **[fact]** read from a committed file or measured here; **[estimate]**
reasoned, not measured; **[analog]** measured here on something that is not T (see 1.3).

## 1. Where 73 GiB and 60 h come from

### 1.1 The 73 GiB

The 73 GiB is the preflight's gate **D3**, checked **before any build**, with every unmeasured
need taken at a "planned upper value" (S2:909–923; PRE-RUN.md:75–77). It is not a measurement of
what the run will use: S2:921–923 says these values "are only a gate before any byte is built"
and are replaced by measured values in D4.

| Item | Value in D3 | Source | Kind |
| --- | --- | --- | --- |
| `B_T` (T's `.lake/build`) | 20 GiB | S2:913 | planned upper value, not measured |
| `B_P` (registered package `.lake`, without `bin/`) | 10 GiB | S2:914 | planned upper value |
| `B_S` (supplement `.lake`, without `bin/`) | 10 GiB | S2:915 | planned upper value; even after the preflight it stays an estimate (S2:694, S2:941–944) |
| `E` × 2 (grid executables, at most two at once) | 2 × 1 GiB | S2:916, S2:686, S1:462 | planned upper value |
| `C` (one scratch control copy: a copy of T's `lib/lean` plus recompiled `Plan`, `Theorems`) | 10 GiB | S2:917, PREREGISTRATION.md:572 | planned upper value |
| `Q` (temporary files of lean, lake, cc, python) | 5 GiB | S2:918 | planned upper value |
| `K` (`ledger-git/`) | 64 MiB | S2:919 | planned upper value |
| `G` (grid chunks in flight, `4 · X · 19,926 · L`, `X = 2`, `L` = 8,192 B) | 1,305,870,336 B ≈ 1.22 GiB | S2:692–697, PREREGISTRATION.md:581–584 | derived; `L` is a default, not measured |
| `R` (run directory without scratch) | ≤ 60 MB | S1:464–476 | derived bound from committed result sizes |
| **need** | ≈ 58.3 GiB | sum | |
| margin `max(1 GiB, ⌈0.25 · need⌉)` | ≈ 14.6 GiB | S2:703–704 | registered rule; the 25 % is an open threshold (NOTES:93–94) |
| **required** | ≈ 72.9 GiB ("about 73") | PRE-RUN.md:77 | |

So the six planned values of `B_T`, `B_P`, `B_S`, `E` × 2, `C` and `Q` total 57 GiB of the 58.3 GiB, and `K`
(64 MiB) is a planned value too (S2:919). Only `G` and `R` are derived, and `G` rests on the
default line length `L` = 8,192 B, which S2 fixes for an unmeasured `L` (S2:696).

### 1.2 The 60 h

The 60 h is the run ceiling `CEIL` = 216,000 s of used invocation time (S2:389–390), a constant the
maintainer fixed and kept on 2026-12-22 (NOTES:85; S2:1137–1138). It is a cap, not a forecast.
What the run is expected to use, from S1's estimate (S1:419–429, from run 3's log):

| Part | A | B planned | B worst | Basis |
| --- | --- | --- | --- | --- |
| steps 1–5 (20 shards at a planned 10 min, S1:415) | 0.5–1 h | 1 h | 1 h + T's build | planned, not measured per shard [estimate] |
| step 6: 32 × 7.4 min + subset | 4.0 h | 4.0 h | 4.0 h | run 3 step 9: 14,324 s (S1:394–397) [fact] |
| SV: 32 blocks | 2.0 h | 6.4 h | 6.4 h | 3.7 or 12 min per single-path block (S1:398–406) [estimate: the range is not narrowed by any committed file] |
| M1, M6, M13 | 0.75 h | 2.4 h | 19.2 h | predicted stops (PREREGISTRATION.md:309); worst = every block |
| M2c, M4c, M10c, M11c: 128 blocks | 7.9 h | 25.6 h | 25.6 h | same per-block range |
| subsets and repeats | 0.5 h | 0.6 h | 0.6 h | run 3 (about 1 min per subset) |
| **total** | **≈ 16 h** | **≈ 40 h** | **≈ 57 h** | S1:429 |

Not included (S2:421–423): the start allowance `UP` (≥ 300 s, S2:434) of each of about 12/30/43
invocations (S1:437), the cold-cache cost of each resume (unmeasured), the build of T from nothing
(unmeasured; S1:407–408), and the reserve `RES` for the repeats (S2:402–410), which only moves the
point where the ceiling cuts.

The window comes from the tool: `BUD` = 6,000 s and `DEAD` = 6,600 s, "below the tool's 7,200 s
stop of a background task" (S2:432–435). `FRESH = BUD − UP`. A `build`-kind estimate `P` with
`⌈1.5 · P⌉ > FRESH` makes `2.build.packages` unrunnable (`planned`) and ends the run
`ended-infeasible` (S2:466–471). With `UP` = 5 min, that happens when T's build from nothing
exceeds 63 min 20 s (S2:647–658).

### 1.3 What is measured, and what this study measured

- **[fact, run 3]** With T already built, steps 2–8 of run 3 took 83 s together (log section
  times 02:18:18 → 02:19:41, `results/check-59c8a22.log`:18–157), including 15 module
  elaborations (about 3 s), the axiom controls with scratch copies (36 s) and 12 executable
  builds (20 s). The log shows "261 jobs" for T and "101 jobs" for the package (log:19–20). A Lake job is
  not the same unit as an `.olean` file, so these counts do not compare directly with the analog below. The package
  depends on "Lean core and evidentc only, no mathlib" (`../lakefile.toml.in`:3).
- **[fact]** `results/elaboration.txt` holds module names, hash prefixes, elaborates or not, and
  the error lines of the modules that did not elaborate (for example `M2.lean:117:36`). It has no
  sizes or times. No `MEASURED.md` exists yet (PRE-RUN.md:141–146).
- **[analog]** Existing build directories of other commits of the same library, with the same
  toolchain (Lean 4.36.0), already present in the scratch area, were sized with `du` (read only,
  nothing built): the library's `.lake/build` is 124–145 MiB for 120–130 `.olean` files, its
  `std` package 13 MiB; one Lean executable of the same repository is 118 MiB (124 MB). These
  are **not T** and not the trial package; they show only the order of magnitude. They observe
  nothing of this study's results.
- **[estimate, from the analog]** `B_T` ≈ 0.15–0.5 GiB, `C` ≈ `B_T`'s `lib/lean` ≈ 0.15–0.5 GiB,
  `B_P` and `B_S` ≈ 0.05–0.5 GiB each, `E` ≈ 0.01–0.15 GiB, `Q` ≈ 0.1–1 GiB. Sum with `G`, `R`,
  `K`: ≈ 1.9–4.6 GiB; margin = the 1 GiB floor at the low end, and 0.25 × 4.6 ≈ 1.16 GiB at the high end;
  **required ≈ 2.9–5.8 GiB, so about 3–6 GiB**, about a
  twelfth to a twentieth of 73 GiB. This is an estimate until D4.

## 2. Candidate reductions

None of the candidates below changes a cell, a check, the stop rule, the order, the shard list or
a control. "Approval" means a change to registered text before S, listed in section 12 and
reviewed under 15.14.

### Disk

| # | Change | Saves (est.) | Rule touched | Changes what can be concluded? | Risk | Approval |
| --- | --- | --- | --- | --- | --- | --- |
| D-1 | **Lower D3's planned upper values** to a sized guess (e.g. `B_T`, `B_P`, `B_S`, `C`, `Q` 2 GiB each, `E` 0.5 GiB). Need ≈ 12.3 GiB, required ≈ 15.4 GiB | ≈ 57 GiB at the gate; nothing at D4 | S2:909–923 (D3). Listed as an open threshold (NOTES:93–94) | No. D4's measured table and 15.8's checks before every invocation and shard stay binding | A value too low only lets a preflight build start; the 30 s `avail ≥ margin` guard stops it (S2:871–872), printed "exceeds" | Yes (threshold of question 8) |
| D-1b | **Staged gate**: D3 per build, each before its own build, with earlier items at their measured size | gate ≈ the measured need + margin, ≈ 3–6 GiB | S2:721–722, S2:909 ("before any build") | No | Same guard as D-1 | Yes |
| D-2 | **Peak by phase instead of the sum**: `C` lives only in step 5 (deleted before the next copy, PREREGISTRATION.md:499), `E`·2 and `G` only in steps 6–8 | min(`C`, 2`E`+`G`): ≈ 0.2–1.2 GiB measured; 10 GiB at planned values (73 → ≈ 60 GiB) | 15.8's `need(f)` as a sum (S2:702), and its claim "never less than the true need" (S2:733–737) | No | An error in the phase model gives `ENOSPC`, a permanent `error` (S2:767–768) | Yes, with re-review of 15.8 |
| D-3 | **Delete each path's own module outputs** after its executable hash is recorded | ≤ `B_S` (≈ 0.05–0.5 GiB) | 15.12's closed deletion list (S2:1125–1130); 14.5's rebuild-hash rule | No | A needed rebuild (interruption, `8.repeat.SV`) must give the same executable hash, which is unchecked (RESUME-NOTES.md, "Executable rebuilds"); a mismatch voids the run. Saves nothing in the registered count unless D-2 is adopted | Yes. **Not recommended** |
| D-4a | **Reflink** (`cp --reflink=always`) for `C` | physical ≈ `B_T`'s `lib/lean` (≈ 0.15–0.5 GiB) | 15.8 measures with `du`, which counts a reflinked file in full (S2:708), so the registered need does not fall unless the measurement changes | No: a reflink is a byte copy with copy-on-write | Fails loudly on a file system without reflink | Only if 15.8's measurement is changed |
| D-4b | **Hardlinks** for `C` | as D-4a | as D-4a, and "a copy of T's `lib/lean`" (PREREGISTRATION.md:572) | Possibly: a recompile that writes in place would alter T's own `.olean` files, which every later build reads | High: silent change of T's build | **Reject** unless write-by-replace is proven |
| D-4c | **overlayfs** for `C` | as D-4a | as D-4a | No | Needs privileges, or `fuse-overlayfs`, whose `fuse.*` type is refused for `RUN_DIR` (S2:756–758) | Yes. Not recommended |
| D-5 | **Build only the modules a path reaches** | a few mutant `.olean` files (MiB each, est.) | the content of `2.build.packages` (S1:51) | No | Little gain | Yes. Not worth it |
| D-6 | **Measure `L`** from the harness's self-cases on the unmutated product, keeping only the longest line length | `G` from 1.22 GiB to ≈ 0.6 GiB if `L` ≈ 4 KB | S2 decided not to measure `L`: 15.8 replaces 8.3's bound (S2:677), an unmeasured `L` is 8,192 B (S2:696), harness cells are forbidden in the preflight (S2:798), and P4 prints `L` as "not measured" (S2:1050). PREREGISTRATION.md:574 defines `L` over grid cells | Possibly: the self-cases print pass/FAIL per case (run 3 log:144–156), so running them could observe results | High: observing a result before S | Yes, as a change of S2. **Not recommended; dropped from the best combination** |
| D-7 | **Smaller margin** | at the low end of the measured sizes the 1 GiB floor dominates (at the top end the 25 % margin, 1.16 GiB, does); only lowering the floor helps (≤ 0.75 GiB) | S2:703–704 (open threshold) | No | `ENOSPC` is a permanent `error` | Yes. **Not recommended** |
| D-8 | **Resumable segments of bounded disk** | same as D-2; the shards already resume (14.5) | as D-2 | No | as D-2 | Yes (it is D-2) |

### Time

| # | Change | Saves (est.) | Rule touched | Changes what can be concluded? | Risk | Approval |
| --- | --- | --- | --- | --- | --- | --- |
| T-1 | **Longer window** (`BUD`, `DEAD`), by running the driver on the maintainer's machine outside the tool's 2-hour background limit (for example a plain terminal or a user service), e.g. `BUD` = 6 h | ≈ 35 fewer invocations at B worst, so ≈ 3 h of `UP` at 5 min plus their cold starts; and T's fresh build fits if `⌈1.5 · P_T⌉ ≤ BUD − UP`, which removes the accepted `ended-infeasible` | S1 14.7 (100 min); S2:432–435. It starts shards that S1's 100-minute window would not start, so it is a new exception to 15.12 (S2:1119–1122): it must be listed in 15.13 and in the review list of the notes (NOTES:105–106). `DEAD`'s stated basis, the tool's 7,200 s stop (S2:433), must be redefined | No change to cells, checks, the stop rule or the order, **provided** the new constants are fixed before S and reviewed; which shards end "unrunnable" changes (fewer) | A lost invocation loses at most the shard in progress, as now | Yes |
| T-2 | **Lower `UP`'s floor** (300 s) to the measured startup × 2 | up to (300 s − measured) × number of invocations | S2:434 (open threshold) | No | Small `FRESH` errors | Yes. Small gain |
| T-3 | **More `WORKERS`**, only on a machine already owned with more cores | grid time roughly in proportion, if CPU-bound (unknown: run 3's step-10 gap is unexplained, S1:396–404) | `WORKERS` in the manifest, section 11 | No in design; cache and nondeterminism risks (RESUME-NOTES.md) are only partly tested by the repeats | Memory | Yes. Not on the 4-CPU container |
| T-4 | Replace the planned 10-minute estimates of steps 1–5 by smaller values | — | S1:415, S2:442 | Lowering a planned estimate starts a shard S1 would not start | — | **Not allowed** (would loosen S1) |

The remaining time is cell work (637,632 cells per full path, SV in full, the stop rule, the
order). It cannot be reduced without changing what can be concluded. The ceiling stays at 60 h.

## 3. The smallest environment

Best combination: D-1b (or D-1), D-2 optional, and T-1. D-6 is left out (see its row).

- **Disk [estimate]:** about 3–6 GiB free on one local file system, held for the whole run
  (with D-1 instead of D-1b, about 15.4 GiB free at the preflight's gate). Plan for headroom
  until D4 is measured.
- **Time:** exclusive use of the machine for up to 60 h of invocation time (the ceiling,
  unchanged); expected about 16–57 h plus startups (S1:429). With T-1 the run no longer ends
  `ended-infeasible` merely because `⌈1.5 · P_T⌉ > FRESH`, that is a fresh build of T above
  63 min 20 s at `UP` = 5 min (S2:647–658).
- **Other needs (unchanged, PRE-RUN.md:155–170):** durable local `RUN_DIR`, the same machine for
  the preflight and the run, no other heavy work, kernel-log access, both clocks. CPU and memory
  (4 CPUs, about 15 GiB) are not yet known to be enough.

**A ~1.5 GB shared container: no.** Even its fixed terms do not fit: `G` (0.6–1.2 GiB) plus the
1 GiB margin floor is 1.6–2.3 GiB (S2:22–25) before any build, and with the estimated builds the
need is about 3–6 GiB. The free space is shared and moves (0.8–1.0 GB on 2026-12-22,
PRE-RUN.md:159; 1.5 GiB at the time of this study on a disk 98 % full), the scratch area may be
cleared (PRE-RUN.md:161), the tool stops background tasks at 2 h, and use is not exclusive. No
combination of the reductions above changes this.

## 4. What must be measured first

These are preflight items of S2 (S2:778–792, 927–950), with conditions on their order:

0. **Before anything:** the preflight runs only on the machine that will run S (S2:772). Its
   driver files are not written yet (PRE-RUN.md:141–146), and T5 needs them. The estimation-build
   text must be committed to the branch of S before that build starts (S2:838).
1. **D3 comes first and builds nothing if short** (S2:721, S2:921–922). On a machine without
   about 73 GiB free, B1–B5 cannot be measured at all **unless D-1 or D-1b is approved first**, as a
   change of S2 before the preflight starts.
2. **B1, T from nothing**: wall time, peak memory, `B_T`, `R0`, `H`. This decides both the disk
   estimate and whether T-1 is needed to avoid `ended-infeasible`.
3. **B2**: `B_P`, `E`, the package build time.
4. **B3, the estimation build**: `B_S` and the build estimate, observing only time, peak memory,
   bytes and `size-usable` (S2:822–835).
5. **B4 and B5**: `C`, `Q`, `K`.
6. **T5**: startup time, so `UP` and `FRESH`, once the driver exists.
7. If D-4a is chosen: a reflink test on a dummy file. It is **not** in 15.9's allowed list, so it
   needs to be added by an approved change before it is made.

`L` is not measured (D-6 is dropped).

**None of these may observe a formal result**, and none needs to: no grid or subset cell, no
inspection mode (`refs`, `libs`, `axioms`, `deps`) on any copy or T, no oracle `grid` or `subset`,
no comparison, no build or elaboration of M2c, M4c, M10c, M11c or SV, and no build message of a
mutant (S2:794–835). The per-block grid time (3.7–12 min) **cannot** be measured before S without
running cells, so the 16–57 h range stays an estimate until the run's first verified single-path
shard.
