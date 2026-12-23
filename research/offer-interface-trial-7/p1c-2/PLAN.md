# P1c-2: the one re-estimate of resources, v2, fixed before it is measured

Status: **v2**, written before any measurement of P1c-2. Nothing in it has been measured. It
needs an independent review before anything is measured. v1 (`743c4be`) is kept unchanged as
`PLAN-v1.md`, "v1 (superseded before any measurement)". v2 revises v1 against two inputs: the
final P3 (`p3/`, accepted in `p3/REVIEW.md`, `p3/SHA256` with SHA-256
`f4cb60ce23f3b538b3c0e9de90fdd260dafb520efc7943ee3a6c291c04952cad`, at `290c79c`), and the eight
findings of `REVIEW-1.md`. This is still the one change of method the maintainer approved. v2 fixes
that change before measuring; it is not a second change. `PR:<n>` is a line of
`PREREGISTRATION.md`, and `run.sh:<n>` a line of `p3/run.sh` at `290c79c`.

## 1. Why this exists: a deviation from the plan

The calibration of P1c (`p1c/`, `7c7f889`) applied the estimate formula committed before it ran
(`p1c/PROBLEMS.md` section 6, at `ed4efed`). Its result: **Phase M estimate × 1.5 = 139.2
minutes**, above the 60-minute limit of section 9 (PR:807-808), so the trial was **not registrable
as planned**. That result was returned to the maintainer and stands as the result of the first
method. `p1c/` is not changed.

The maintainer then approved **one** change of the estimation method, on these conditions. **This
change was made after the first estimate was seen, and it is a deviation from the plan.**

- The original method and its 139.2-minute result are kept.
- The new targets, method, formula and acceptance rule are fixed before measuring, and are
  reviewed independently.
- What is measured is close to the real wrapper and trial files, and depends neither on F's
  outcome nor on any trial result.
- Fixed costs (file reading, import, initialisation) are estimated.
- Unchanged: the factor 1.5, the factor 4, the 60-minute limit of each stage, the mutants, and the
  verdict and refutation conditions.
- Both Phase M and run 1 must meet the condition.

If the re-estimate does not meet the condition, the trial is recorded as **not registered**, and
no further change of method is made.

## 2. What is not changed

- The factor 1.5 on each estimate. The factor 4, and the bounds P1c derived with it:
  `maxRecDepth` 16384, `maxHeartbeats` 111826 (that is, 111,826,000 heartbeats), and the per-step
  wall limits of `p1c/CALIBRATION.md` section 4.
- The 60-minute abort of each of Phase M and run 1 (`run.sh`:37, :80-103).
- The mutants (`p3/mutants/`), every verdict and refutation condition, and P1c's problem list.
- P1c measurements reused as they were measured (`p1c/CALIBRATION.md`):
  - BM-cold 865.0 s (main's cold build);
  - BF-part-Range 17.2 s, BF-part-Offer 16.1 s, BF-part-Select 22.2 s, BF-part-Feasible 11.1 s;
  - the tool E self-test 10.2 s;
  - the 100 per-problem heartbeat and ms rows (`p1c/logs/analysis.md`).
- The dummy printer's rate is **not** reused for the grid (REVIEW-1, finding 1).

## 3. What the estimate is about: p3 at `290c79c`, counted mechanically

`tools/count.py` (SHA-256 `cb14b0e0d7f66031bec285f9e70dbf06bfd86a19596c58789f0a94ffefc12fc9`)
reads only the text of `p3/lean/` and `p3/run.sh`. Its rules are in its docstring and in section
5.2. Its output on `p3/` at `290c79c`, fixed here:

| Quantity | Count | Source |
| --- | --- | --- |
| Lean files of p3 / package modules / mains | 131 / 76 / 54 | `p3/lean/` |
| `LEAN_BASE`, `OUT_TAGS`, `LEAN_OUTCOME`, `LIBRARY_ROWS`, `OUTPUT_ROWS` | 5, 18, 32, 15, 18 | `run.sh`:44-50 |
| `mains/axioms/*.lean` (run 1 axiom steps) / their `#print axioms` lines | 33 / 48 | `run.sh`:481-487 |
| Phase M wrapper `lake build`s / modules compiled | 18 / 18 (each `Wrappers/<row>` imports only F's library) | `run.sh`:377-380 |
| Phase M wrapper definitions / their lines / proof declarations | 23 / 168 / 0 | |
| run 1 `lake build` targets in the loop / modules compiled | 75 / 75 | `run.sh`:474-477 |
| run 1 loop: definitions / their lines / proof declarations / calibrated proofs | 185 / 1187 / **56** / 0 | |
| run 1 at main (`T7Fixtures`): definitions / lines / proofs / calibrated | 9 / 27 / 5 / 2 | `run.sh`:529-531 |
| `mains/T7Meta.lean`: definitions / lines | 35 / 294 | |
| out mains (`mains/out/*.lean`) / `T7GridPrint` | 19 / 1 | |
| T7Meta runs in run 1: IS rows (14 rows), SC rows (5), IS controls at main | 1 + 5 + 1 = 7 | `run.sh`:488-491, :530-531 |
| grid cells (`tools/grid.py --count`) | 35,156 (F 32,768, I 256, S 340, G 1,792) | `p3/GRID.md` |
| grid evaluations in run 1: grid-F, out-F, 18 output mutants | 20 | `run.sh`:496-526 |

**Coverage rule.** The estimate covers only the files that `p3/SHA256` fixes at `290c79c`. If any
file listed there differs when P1c-2 is measured, or `count.py`'s output differs from this table,
the estimate does not cover P3 and the trial is **not registrable**. No count is raised after
measuring.

## 4. Rules fixed before measuring

- **Rule S (stand-ins only).** Everything is measured at `main` (`fee578ce…`), with F's toolchain.
  - Not elaborated or run: any p3 wrapper, `Neg/`, `SpecT/`, `Sel/`, `Eq/` or `T7Chain*` module,
    any outcome module or main of F, the grid at F, any mutant, and the reference.
  - Of F, only file sizes and file counts are read (M2).
  - Real p3 code runs only where P3 already places it before P4 at `main`: `T7Fixtures` and
    `T7Meta fixtures` (`p1c/DECISIONS.md` item 2; `run.sh selftest`, :603-609), `run.sh text`
    (:596-602), and p3's Python tools on stand-in inputs.
- **Rule C (cold and warm).** Each measurement runs 5 times in a row, and the **largest** of the 5
  is used.
  - Run 1 of the 5 is "cold": immediately after `sync; echo 3 > /proc/sys/vm/drop_caches`.
  - Where that write is refused (a container), run 1 is instead the first run after a fresh
    `cp -a` of the build directory into a new checkout, made just before. The record says which.
  - P1c's reused values are used as measured.
- **Rule P (proof forms, REVIEW-1 findings 3 and 7).** A proof declaration is costed at the
  measured cost only if it is **calibrated**, as `count.py` decides:
  - Calibrated means: it is in a module of the `main` package (`T7Fixtures`), and its text uses no
    tactic word of `count.py`'s `TACTICS` (among them `rfl`, `cases`, `obtain`, `dsimp`, `split`,
    `unfold`, `rw`, `refine`, `show`).
  - Every `simp only [L]` in it must have L within P1c's group-S lemmas (`SIMP_LIST`).
  - Every other proof declaration, and every evaluating command (`#eval`, `#guard`, `#check`,
    `#reduce`), is **uncalibrated**. This covers all 56 proof declarations of run 1's loop,
    including row A6's `decide` that evaluates F's printer.
  - An uncalibrated item is costed at the heartbeat bound times the slowest measured time per
    heartbeat: **c_unc = 111,826,000 × s_max**, with s_max = the largest (ms + 1) / heartbeats
    over the 100 `_hb` rows of `p1c/logs/analysis.md`. The + 1 covers the floored ms. That is
    4 / 16712 ms (K4) = 2.3935e-4 ms per heartbeat, so **c_unc = 26.77 s**.
  - An item past the bound is a resource shortage, which the trial classifies itself (PR:563).
    So this is an upper cost of an item within the bound.
  - If M4 (below) measures a larger cost per proof, c_unc takes M4's value.
- **Rule D (declarations).** `count.py` counts declarations, definitions, proofs, `#print axioms`
  lines and imports, by the rules in its docstring.
  - A module compiled by a `lake build` target includes every not-yet-compiled package module that
    the target imports, transitively, in `run.sh` order.
- **Rule K (meta checks, finding 2).** 7 T7Meta runs, at the row counts fixed in p3: 14 IS rows
  (`rowsF`) and 5 SC rows (`specRows`).
  - An SC run is costed as T7Meta's own cost plus a walk of **every** constant of the imported
    environment (M5w), times r. No closure walk can visit more.
  - If p3 has more rows than these, the coverage rule applies.
- **Rule F (failure of a measurement).** If a stand-in does not elaborate or does not run, or a
  measurement cannot be made as written, it is recorded as written. It is not repaired, and the
  re-estimate is not obtained: the result is **not registered**.

## 5. What is measured (P1c-2), at `main`

The scratch checkouts used here are fresh ones under `TRIAL_TMPDIR`. They are never the
`MAIN_CHECKOUT` or `F_CHECKOUT` that run 1 will use, because `package` stops when `research/t7pkg`
exists (`run.sh`:322). The synthetic files come from `tools/gen2.py`, which is committed and
reviewed before any measurement (it is not part of this commit; its review is part of this
plan's review). It writes:

- `Cal/Defs.lean`: 10 copies, in namespaces `Cal.N1`…`Cal.N10`, of the definitions of P1c's
  calibration header (`p1c/lean/CalMeta.lean`, namespace `Cal`). These definitions elaborated in
  P1c.
- `Cal/Proofs.lean`: the P1c problems S1, S2, S3_n12, S4_k3, A1_n12_L512, A2_n12_L512,
  A4_k6_L512 and H1, byte for byte from `p1c/lean/Cal*.lean`, each as an `example` without `#cal`,
  under `maxRecDepth` 16384 and `maxHeartbeats` 111826.
- `mains/Cal/Walk.lean` and `mains/Cal/Grid.lean` (M5w, M6).
- `ref_standin.py` (M7r).

| Id | What | Output |
| --- | --- | --- |
| M1 | `lake env true`; `lake env lean` on a file with one `def`, importing (a) `Evidentc` (main's whole library), (b) `Lean` | L_env; I_E = M1(a) − L_env; I_L = M1(b) − L_env |
| M2 | File sizes only: bytes of `.olean` in the import closure of main's `Evidentc` and of F's `Evidentc.Realization.GenerateExamples` (F's build, `du -b`); bytes of `.lake`+`std/.lake` of main's and F's builds; counts of `Evidentc/**/*.lean` at main and F (`git ls-tree`) | r = max(1, F/main olean bytes); r_c = cache bytes F/main; r_m = max(1, module count F/main) |
| M3 | `package.py main` into a fresh main checkout, plus `Cal/Defs.lean`. `lake build OfferTrial.Cal.Defs` (B_defs), then again with nothing changed (L_fix, the trace check of every job) | c_def = (B_defs − L_fix − I_E) / n_defs; c_line = (B_defs − L_fix − I_E) / lines |
| M3b | In the same package: `lake build OfferTrial.T7Fixtures` (real, before P4) | B_fix |
| M4 | In the same package: `lake build OfferTrial.Cal.Proofs` | m4 = (B − L_fix − I_E) / 8 (rule P) |
| M5 | `lake env lean --run mains/T7Meta.lean fixtures` in that package (real, before P4) | E_meta |
| M5w | `lake env lean --run mains/Cal/Walk.lean`: `importModules [Evidentc]` at main, then the closure walk of SC's step 2 (types and values, `getUsedConstants`, visited set) from **every** constant | W_all |
| M6 | `tools/grid.py` writes the 35,156 cells. Then `lake env lean --run mains/Cal/Grid.lean CELLS OUT`, importing `Evidentc.Realization.Examples` at main. Per cell, 1 unit (groups F, I, S) or 3 units (G). A unit is: `Plan.toRust?` (even cell index) or `Plan.toWgsl?` (odd) on the fixtures of `Examples.lean`:242-255 at main; `Evidentc.Sha256.hex` of the printed text; `Assurance.check Examples.claims` on 3 requirements. Each line is a JSON object with the six keys of `p3/GRID.md` and one string padded to 2048 bytes | G_eval = M6 − L_env − I_E |
| M7 | p3's `compare.py` on M6's output against itself, and against a copy with one cell changed; `project.py`, `positive.py` and `errset.py` on files of the same size; `ref_standin.py` (Python: per cell, 3 SHA-256 values of 2 KB and one `json.dumps` of a 2 KB line) | CMP, PRJ, POS, ES, R_ref |
| M8 | `lake env lean --run p3/tools/toolE/StmtDiff.lean <every module of main's Evidentc>` at main | TE |
| M9 | main's `tests/library/check.sh` in a built main checkout (its blob is equal at F, R1) | CS |
| M10 | `cp -a` of main's `.lake` and `std/.lake` (CP); `run.sh`'s `manifest` of that copy (MAN); `git worktree add`/`remove` at main (WT); `lake build` in a fresh checkout with a copied build, nothing changed (L_copy); `sha256sum -c p3/SHA256` (I6) | |
| M11 | Integrity stand-ins: run.sh's git commands of I1 (36 × `rev-parse` + `in_a0` with HEAD in place of A0), of I3-I5 at main, and of I2 (`ls-remote` and `fetch` of this branch) | GI1, GI35, NET |
| M12 | `p3/run.sh text` (the mutate.py, identity.py, b1.py and classify self-tests; text only) and `b1.py modules` at main | TXT, B1M |

## 6. The formulas

D(m) is the cost of one module's content:
**D(m) = max(n_def·c_def, n_line·c_line) + n_proof·c_unc + n_eval·c_unc**, where n_* are
`count.py`'s counts for m. For T7Fixtures' 2 calibrated proofs, m4 is used in place of c_unc.

A module compiled by one `lake build` costs **I_E·r + D(m)**. Each `lake build` invocation adds
**L_fix**. Each `lake env lean [--run]` adds **L_env + I_E·r**, or **L_env + I_L** for a file that
imports only `Lean`.

**Phase M** (`run.sh`:333-386, every step and non-step command in order):

```
PM = I6 + GI1 + MAN·r_c                                          check_i6, check_i1, check_i8 before (:337)
   + Σ_{15 library rows} [ WT + CP·r_c + PY + L_copy + B_part(row) + 3·ES + WT ]   (:340-373)
       B_part: Range 17.2 (A1-A3), Offer 16.1 (A4-A10, O8′), Select 22.2 (A11, A12), Feasible 11.1 (O6, O7)
   + PY + CP·r_c                                                 package F, cache_in (:375)
   + Σ_{18 wrapper targets} [ L_fix + ES ] + Σ_{18 modules} [ I_E·r + D(m) ]        (:377-380)
   + MAN·r_c                                                     check_i8 after (:382)
```

**Run 1** (`run.sh`:457-536, every step and non-step command in order):

```
R1 = GI1 + NET + GI35 + I6 + MAN·r_c                             I1, I2, I3-I5, I6, I8 (:461-463)
   + TXT + ES + R_ref                                            selftests_text (:404-431)
   + CP·r_c                                                      cache_in F (:467)
   + 865.0                                                       build-main, cold (BM-cold; :468)
   + 10.2 + 2·B1M + TE + TE·r_m + PY                             b1: tool E self-test, modules, main, F, check (:435-455)
   + PY                                                          package F (:470)
   + 75·L_fix + Σ_{75 modules} [ I_E·r + D(m) ]                  the build loop (:474-477), T7Wrappers' successors included
   + 32·ES                                                       errset (:478-480)
   + 33·(L_env + I_E·r + PY) + 48·c_unc                          axioms mains and shards.py (:481-487); a print costed as uncalibrated
   + (L_env + I_E·r + E_meta) + 5·(L_env + E_meta + W_all·r)     is-rows, sc-spec (:488-491)
   + CS·r_m                                                      check.sh at F (:493)
   + PY + 20·(L_env + I_E·r + G_eval)                            grid.py, grid-F, out-F, 18 out rows (:495-526)
   + R_ref + 21·CMP + 18·PRJ + 2·POS                             reference, compare (B3, identity, 18 rows, control), project, positive
   + R_ref + CMP + (L_env + I_E·r + c_unc) + 3·PY                controls (:539-593): faulty reference, extra axiom, shards, import scan
   + PY + L_fix + I_E + D(T7Fixtures) + E_meta                   package main, is-controls (:529-531)
   + MAN·r_c                                                     check_i8 after (:533)
```

Notes on the terms:

- PY is the largest measured wall of one `python3 -I` start of a p3 tool with a small input (M12).
- Build-main is costed cold: `run.sh` neither copies a build into `MAIN_CHECKOUT` nor requires one
  (:9, :468).
- The 19 out mains' own definitions are inside G_eval's file cost, since M6's file has its own
  `main`.
- Each of the 20 grid runs pays L_env + I_E·r once (finding 1). An output mutant's library needs no
  rebuild: `Out/<row>` was compiled in the build loop.

## 7. Acceptance

- **Registrable only if PM × 1.5 ≤ 60 min and R1 × 1.5 ≤ 60 min**, with every term measured as
  written, the coverage rule of section 3 met, and no measurement failed (rule F).
- Otherwise the trial is **not registered** and returned to the maintainer. No further change of
  method is made.
- The re-estimate is a resource estimate, not a result of the trial and not evidence about H7.

## 8. What this method does not measure, stated in advance

- **Grid evaluation at F.** G_eval is a stand-in on main's functions. The real printer's work per
  cell is not measured (it would evaluate F).
- **The reference.** It is written in P6, after Phase M. R_ref is a Python stand-in, not the
  reference.
- **check.sh and tool E at F.** Both are measured at main and scaled by r_m.
- **I2.** It uses the network, and its time varies.
- **Uncalibrated proofs.** They are costed at their bound (rule P), an upper value, and not
  measured.

## 9. Points found in `run.sh` while writing this (P3 is not changed here)

- `package` stops when `research/t7pkg` exists (:322). Phase M and run 1 both package F in
  `F_CHECKOUT` (:375, :470). `run.sh selftest` and run 1 both package main in their checkout
  (:607, :529). With the same checkouts, run 1 would stop at its `package` step.
- Build-main has no cached build (:468). It costs a cold build of main (865.0 s in P1c), unless
  Amendment 0 provides a built `MAIN_CHECKOUT`, which `run.sh` does not check.
