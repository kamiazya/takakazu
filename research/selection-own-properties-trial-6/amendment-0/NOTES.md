# Trial 6, pre-registration objects (Amendment 0 inputs), 2026-12-21

Authority: `research/selection-own-properties-trial-6/PREREGISTRATION.md` at `65cc59b`
(branch `origin/claude/select-own-properties`). Nothing committed, tagged, pushed; no branch made.

## Environment

- Lean `leanprover/lean4:v4.36.0` (Lake 5.0.0-src+611c117), no mathlib, `LEAN_NUM_THREADS=1`,
  one Lean build at a time, 4 cores, 15 GiB RAM. Disk before the first build: 1567 MB free;
  lowest seen: 1410 MB (threshold 350 MB never approached).
- `origin/main` today: `e810e5fdea59cacabd15fd3dce3c9fbca098f7b6` (2026-12-21 05:32 UTC, #858).
- E: `eb2b02f8156515ef665b7b2bde70d38dd0d526eb`, worktree `../E` (its `.lake` later moved to `../Ep`).
- E′: worktree `../Ep` = E plus changes (i)-(iii), **uncommitted** (E′ has no SHA yet).

## Commands (in order)

```sh
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
git -C <repo> fetch -q origin
git -C <repo> worktree add --detach t6/E eb2b02f
# memrun.py: own sampler of the session's total RSS, kill above 8 GiB (tools/memrun.py)
(cd t6/E && python3 -I tools/memrun.py resources.log -- lake build)       # 1st try: stopped at 195/251
(cd t6/E && python3 -I tools/memrun.py resources.log -- lake build)       # resumed, rc 0, 251 jobs
(cd t6/E && lake env lean --run <tk-t2>/research/realization-offer-trial/oracle/stmtdiff/StmtDiff.lean \
   Evidentc.Realization.Select Evidentc.Realization.SelectControls) > toolE/stmtdiff-S-E.txt
git -C <repo> worktree add --detach t6/Ep eb2b02f
mv t6/E/.lake t6/Ep/.lake; mv t6/E/std/.lake t6/Ep/std/.lake
python3 -I tools/make_select.py E/…/Select.lean src/insert.lean src/bullet.txt src/Select.lean; cp → Ep
(cd t6/Ep && lake build Evidentc.Realization.Select)                       # rc 0
(cd t6/Ep && lake build)                                                    # rc 0, 251 jobs (library target)
(cd t6/Ep && lake env lean --run …/StmtDiff.lean Evidentc.Realization.Select Evidentc.Realization.SelectControls) > toolE/stmtdiff-S-E′.txt
(cd t6/Ep && TMPDIR=t6/tmp bash tests/library/check.sh --update)            # rc 0: 2272 theorems, 98 shards
git -C t6/Ep -c core.quotePath=false diff --no-color --no-ext-diff --src-prefix=a/ --dst-prefix=b/ -U3 eb2b02f > expected/hunks-E-E′.diff
python3 -I tools/bytecheck.py PREREG.md Ep/Evidentc/Realization/Select.lean   # PASS
python3 -I tools/hunkcheck.py PREREG.md expected/hunks-E-E′.diff              # PASS
(cd t6/Ep && lake env lean out/OfferTrial/T6Spec.lean)                       # rc 0, no output
```

Tool E: trial 4's `oracle/stmtdiff/StmtDiff.lean`, sha256 `02a5566a…b412777f` (equals the value
pinned in trial 5's check.sh), used from the worktree of `92b53fd`, unchanged.

## Results

| Item | Result |
| --- | --- |
| E′ `Select.lean` blob | `aac7d40736077505544d78e54fdfa58970e12d9c` |
| E′ shard `Evidentc.Realization.Select.txt` blob | `2fc628e6695730e0faca5299f96be1aa75bbc6a4` (108 entries) |
| `OfferTrial/T6Spec.lean` blob | `8e65d9a943ae1f61461129b7ef51e5ef6186456e`; prereg block contained verbatim (673 bytes); rest = `import Evident.Verification.Assurance`, `open Evident.Verification`; no syntax correction needed |
| T6Spec elaboration (checked before registration (feasibility)) | rc 0, no message; definitions only |
| E′ library build (checked before registration (feasibility)) | `lake build` rc 0; Select, SelectControls, Offer, OfferExamples rebuilt |
| Tool E, E → E′ (P1b′, checked before registration (feasibility)) | 615 → 620 lines; differing lines: exactly 5, all `+`, the five theorems; 0 removed; 23 value lines at both |
| Generated-constant names | 152 at E, 152 at E′, identical (`toolE/patterns.txt`); none belongs to the five |
| Hunks | 3: docstring bullet (ii), insertion of 54 lines (i), 5 shard lines (iii) |
| Byte check (i), (ii) | PASS (see method below) |
| Axioms of the five | each `[propext, Classical.choice, Quot.sound]` |
| R1 at main/E/E′ | all 11 files and `lean-toolchain` equal at the three; equal to trial 5's values (`357c838`) |
| Blob table E vs E′ | SelectControls `1feca24f…`, Offer `65cb679a…`, OfferExamples `2d35b4cb…` equal; Select differs |

Byte-check method for (i): each theorem's docstring and statement lines occur consecutively in
E′, every line byte-equal to the prereg, except that the final statement line is followed by
exactly ` := by` (the proof starts on that line, as everywhere in the file).

## Build times and peak memory (own sampler, total RSS of the session)

- E `lake build`, 1st attempt: stopped by the agent's own 600 s background limit at 195/251 (not a
  failure of the build; no resource line recorded); resumed run: 273 s, peak 1.97 GiB total, 1.86 GiB
  single process.
- E′ `lake build Evidentc.Realization.Select`: 3 s, 0.66 GiB; E′ `lake build`: 3 s, 0.90 GiB.
- Tool E at E: 28 s, 2.38 GiB; at E′: 2 s, 2.39 GiB.
- `check.sh --update`: 65 s. Its Lean processes run under `scripts/lean-mem.py` (3 GiB RSS bound
  each) in their own session, so my sampler did not see them (it shows 0.05 GiB): peak **not measured**.
- T6Spec elaboration: 2 s, 0.46 GiB.

## Not built and not elaborated before registration

- No mutant of E′: L6, L7, L8, K1, K2, K3 — none applied, none built.
- No negation theorem (N6-P3x, N6-P4, N6-P8, N7-P4a/b, N8-P3c-about/bare, N8-P8, N8-T4a, NK1/NK2-*).
- No selectivity theorem (Sel-T3x … Sel-T8), no `StmtEq` or its negations.
- No soundness theorem Spec-T_j, no COR, no NCOR-k, no `factsSpec`, no SC, DP, IS, ES.
- No P50 instance, no B1/B2, D or W control, no wrapper (`profileK1/K2/K3/X1`), no trial package.
- `Trial6.profileSpec` / `Trial6.askedOf`: no `#eval`, `#reduce`, `example` or theorem.
- Not run: the classifier, `mutate.py`, `errset.py`, tool E's self-test, a plain (non-`--update`)
  `tests/library/check.sh`. `check.sh --update` ran the repository's own fixtures (discovery test),
  which are not trial code.
