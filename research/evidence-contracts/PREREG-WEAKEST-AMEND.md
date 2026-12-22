# Evidence contracts: alternatives to the weakest-record rule (amendment to the pre-registration)

This amends `PREREG-WEAKEST.md` as committed at `0437b5e9`. That file is frozen and not edited. Where
the two differ, this file governs. It answers an independent review (4 blocking, 10 should-fix, 9
nits) before any definition, fixture or theorem exists. Nothing has been built or run. Every
prediction is still **[hyp]**. Labels are those of the pre-registration.

Notation used below. For a record `e`, write `q := qOf e r lv` (`Core.lean` 218): the product
requirement with `e`'s id, `r`'s subject, `r`'s range as the asked range, the level `lv` and the
allowed names `r.env`. Also `cs := claimsOf evs` and `G := goodFor q r.env` (`Core.lean` 223). Every
rule and property is stated over `evs : List (EvidD scale W)`, scheme D's records with `cidR` ids
(N8). The scheme-C form is out of scope, since B fails there for every rule (KREF-C).

## 1. The rules as formulas (X1, X4, N3)

**Where W0's defeat clause sits.** `Admit` (`Core.lean` 248–249) has two product conjuncts, and the
weakest-record test appears in both:

1. `eServesB` is the product's `serves` on the witness's own claim, so it contains the third conjunct
   of `Requirement.Serves` (1824–1826).
2. `productB` is `adopts`, which is `SatisfiedAllowing` (`RealizationEvidence/Common.lean` 61). Its
   `∃ c, Serves …` contains the same conjunct again.

The shared pieces:

- `Wit e := e ∈ evs ∧ Serves e.contract r ∧ q.Supports e.claim ∧ G e.claim`
- `Def0 e := ∀ d ∈ cs, q.Reads d → d.sameRange e.claim = true → G d`, the weakest-record test over
  the **witness's** range
- `Ref0 := ∀ c ∈ cs, ¬ q.Refutes c` (product `Refutes`; `elsewhere` reads the **ask's** range)
- `WR := q.WellRanged cs`

Theorem **`W0_normal`**: `AdmitD evs r lv ↔ ∃ e, Wit e ∧ Def0 e ∧ Ref0 ∧ WR`. The copy inside
`adopts` is subsumed by taking its `c` to be `e.claim`. This is a proof obligation, not a definition.

| rule | formula (each is `∃ e, Wit e ∧ … ∧ WR`) | defeat copies kept |
|---|---|---|
| W0 | `Def0 e ∧ Ref0` (`AdmitD` itself) | both |
| W5 | `Def5 e ∧ Ref0`, where `Def5 e := ∀ d ∈ evs, q.Reads d.claim → d.contract.key = e.contract.key → G d.claim` | neither: it replaces both with `Def5` (`Key` already contains the range, N3) |
| W1 | `Ref0` | neither; `adopts` is not called |
| W2o | `RefO`, where `RefO := ∀ d ∈ evs, d.claim.status = .refuted → ¬ ImplO r d` | neither |
| W2 | `RefI`, where `RefI := ∀ d ∈ evs, d.claim.status = .refuted → ¬ ServesM .env r.contract d.contract` | neither |

Here `ImplO r d` holds when `d.contract` and `r` have equal handle, convention, error definition and
parameters, `r.accuracy.implies d.contract.accuracy = true`, and `q.elsewhere d.claim = false`. The
overlap is read on the **ask's** range, exactly as product `Refutes` reads it.

**W3** (X4). `Srv := {d ∈ evs | Serves d.contract r ∧ q.Supports d.claim}`. Then
`W3 := ∃ e ∈ Srv, (¬ ∃ d ∈ Srv, e.claim.status ≤ d.claim.status ∧ e.claim.status ≠ d.claim.status) ∧
G e.claim ∧ Ref0 ∧ WR`. In words: some *maximal* serving record (under the partial order `≤` on
`Status`) meets `G`, and there is no applicable product refutation.

Theorem **`W3_iff_W1`** is not definitional. The direction W3 ⇒ W1 is immediate. For W1 ⇒ W3, the
proof takes the W1 witness `e` and picks a maximal `m ∈ Srv` with `e.status ≤ m.status`; one exists
because the list is finite and `≤` is a partial order (`le_trans`, `le_antisymm`). It then uses two
facts:

- **Upward closure** of "reaches the level": `lv.toStatus ≤ e.status ≤ m.status`.
- **Names follow from `Serves`** (theorem `wit_names_of_serves`, §4). A level is `proven` or
  `tested`, and nothing at or above `tested` is `assumed`, so `m.carried = m.contract.env ⊆ r.env`.

`refuted_le` is not the reason. It only shows that a refuted record is never maximal over a non-refuted one.

**W3r** is the other reading: "strongest" ranges over every record `q` reads over the witness's
range, whether it serves or not. It is registered as its own row. It is predicted to be strictly
stronger than W1 (`W3r_imp_W1`; strictness witness N-MAX, §3) and to fail A on N-MAX.

## 2. The proved chain, and what the tiers then mean (S3, S5, S7)

The chain is **W0 ⇒ W5 ⇒ W1 ⇒ W2o ⇒ W2**, each link a universal theorem: `chain_W0_W5`, `chain_W5_W1`,
`chain_W1_W2o`, `chain_W2o_W2`.

| link | reason | strictness witness (`strict_*`) |
|---|---|---|
| W0 ⇒ W5 | equal `Key` ⇒ equal domain ⇒ `sameRange`, so `Def0 ⇒ Def5` | KF1 (keys differ: exact vs within 2) |
| W5 ⇒ W1 | `Def5` dropped | E6 |
| W1 ⇒ W2o | `ImplO` with refuted ⇒ product `Refutes`: the handle fixes the subject, and subject, error definition and parameters fix `cidR`, so the ids agree under `EvidD` (`cidR_of_serves`); overlap is "not `elsewhere`" | KREF3 |
| W2o ⇒ W2 | `ServesM .env` ⇒ `ImplO`, because a well-formed range inside the ask's is not disjoint from it (`WR`) | N-REFO |

What follows from the chain:

- **D is a theorem** for every candidate.
- **Tier 4** (S7) is redefined: an exception to D passes only if it is the refusal of a provably
  false ask. Any other exception fails the rule at tier 4. With the chain, no exception arises.
- **Tier 5** (S3) is redefined: of two rules surviving tiers 1–4, prefer the one whose refusals are a
  **proved subset** of the other's, by the chain. The per-control count is kept for information only.
  It counts the T rows refused where some record `Serves` the ask and reaches the level with allowed
  names. It excludes the C4 row, N-ENV and the KSR witness row explicitly.
- **"✓"** in §5 of the pre-registration means "the outcome the evidence warrants". An R on a true
  ask without an admissible witness (N-ENV, K3/K5b/K6/K6b) is ✓ relative to the evidence.

**S5.** "W1 as the product-expressible first step" is withdrawn as a decision output. It stays as a
remark: W1 is the only candidate stated over the product's `Claim` as it is. W2, W2o and W5 need
research structures (`EContract`, `Key`), so none of them is more product-expressible than another
(N4).

## 3. Controls: base, added record, class (S2, S6, S8, N2, N9)

The classes are decidable predicates on `(r, d)` alone. They do not depend on the base or on the
ask's truth:

- **U**: `d.claim.status ≠ .refuted`
- **L**: refuted ∧ `ServesM .env r.contract d.contract`
- **L″**: refuted ∧ `ImplO r d` ∧ ¬ `ServesM .env …`
- **L′**: refuted ∧ `q.Refutes d.claim` ∧ ¬ `ImplO r d`

They are `Prop`s over function-valued fields, decided per control by `rfl` or by the existing
inequalities (`flip_ne_word`, `mixed_ne_fixed`).

For every control below, theorem `class_<ctl>` states three things: W0 admits the base; W0 refuses
base plus `d` (or, for KSR-w, the witness `ksrE` is refused); and `d` meets its class.

| control | base | added `d` | ask, level | class |
|---|---|---|---|---|
| E6 | `[r4E, r2E]` | estimate `within 1` `[0, 65535]` | `within 1` `[0, 65535]`, tested | U |
| E7 | `[r4E, e7a]` | `e7b` (sampled, `env:b`) | `within 2` `[65536, 93623]`, tested, `env:a` | U |
| Q7D | `[q7Run]` | `q7Smp` (`param:gauss/1000`) | `within 2` `[0, 65535]`, tested | U |
| KF1 | `[kf1E]` | `kf1D` | `r1Req`, proven | U |
| KFUN | `[kfunE]` | `kfunM` | `kconvReq`, proven | U |
| KSR-w | `[ksrE]` | `ksrD` | `ksrReq`, proven (witness level) | U |
| N-NAR(ii) | proof `within 2` `[0, 1000]` | tested `within 2` `[0, 1000]` | `[0, 1000]`, proven | U |
| KREF | `[krefE]` | `krefR` | `krefReq`, tested | L |
| KREF2 | `[kref2E]` | `krefR` | `kref2Req`, tested | L |
| N-LBL | `[krefE]` | refutation at 93624, `wordConvention`, label `"flip"` | `krefReq`, tested | L |
| N-REFENV | `[krefE]` | refutation at 93624 with `env:b` | `krefReq`, tested, allowing `env:a` | L (`Holds` ignores `env`, `Core.lean` 76–79) |
| N-REFO | `[nrefnW]` (tested `within 2` `[0, 93623]`) | refuted `within 2` `[93000, 100000]` | `within 2` `[0, 93623]`, tested | L″ |
| KREF3 | `[kref3E]` | `krefR` | `kref3Req`, tested | L′ |
| KCONV | `[kconvE]` | `kconvR` | `kconvReq`, tested | L′ (convention row) |

Single-record and other controls:

- **N-MAX**: `[kconvE]` plus a proof of `hMixed` `within 2` `[0, 65535]` (`mixed_holds`), filed under
  `fixed`'s subject; ask `kconvReq`, tested. The proof meets `G` but does not `Serve`, so W0 and every
  candidate admit, while W3r refuses: it is W3r's strictness witness, not a class row.
- **N-REFN**: `[nrefnW, krefR]`, same ask as N-REFO. Its refutation is elsewhere, so every rule
  admits; it kills the overlap mutant.
- **N-NAR(i)**: proof over `[0, 65535]` plus tested over `[0, 1000]`, ask `[0, 1000]`. Every rule
  admits; it kills the D mutant.
- **N-ENV**: `[sampled, env:b]` alone. Every rule refuses.
- **N-ILL** (C3's named fixture): `kconvE` plus a `within 2` record of `fixed` over `[10, 0]`, which
  `ct` can build because `EContract.WF` does not require `lo ≤ hi`. Every rule refuses, by `WR`.
- **E vacuity** also gets an admitted singleton, `[r4E]` for `r4Req`'s weaker ask (R4), as N9 asks.

Sources (N2): E6 and E7 are transcribed from `p1/builds/Y/Examples.lean.txt` 239–319
(`evs6 = [r4E, r2E, e6Est]`, `evs7 = [r4E, e7a, e7b]`), and Q7D from `EvidenceContracts/P1a/More.lean`
37 (`Q7_S_false`).

Predicted cells for the new rows (W0, W1, W2, W2o, W5): N-REFENV R R R R R; N-ILL R R R R R; N-MAX
A A A A A (W3r: R).

Predicted A counterexamples (S8): W0 fails on E6, E7, Q7D, KF1, KFUN, N-NAR(ii) and KSR-w; W5 fails
on E6, KFUN, N-NAR(ii) and KSR-w; W3r fails on N-MAX.

## 4. Properties, amended (S1, S4, N1)

- **A** stands as registered, with the permutation form added: `d` may sit anywhere in the list (N8).
- **sA**, the stronger A, is now rule-free (S1). Its hypothesis on the added record is
  `d.claim.status ≠ .refuted ∨ ¬ ServesM .env r.contract d.contract`. Predictions: W2 holds; W2o
  fails on N-REFO; W1 fails on KREF3 and KCONV; W0 and W5 fail as for A.
- Theorem **`strongA_incompatible_Bplus`**, a priori: no rule satisfies D, sA and B+ together. The
  proof uses N-REFO: W0 admits its base, so D makes the rule admit it, and the added record meets
  both sA's hypothesis and B+'s. W2o's sA failure is therefore **forced by B+**, not a defect.
- **`wit_names_of_serves`** (X3): for any record, `Serves e.contract r` ⇒ every name in
  `e.claim.carried` is in `r.env`, when `lv.toStatus ≤ e.claim.status`. It uses `Evid.env_eq`
  (`Core.lean` 199), `Claim.carried` (1011) and `servesKey`'s env row (`Core.lean` 123).
- **E** uses `level_ne_refuted`, `RealizationEvidence/Common.lean` 84 (research code, not product; N1).

**B+ is an interpretation (S4).** The author's decision 5 reads 「反証を見落とさないことを優先」
("give priority to not missing a refutation"). The pre-registration read it as B+: never miss a
refutation whose counterexample could lie in the asked range. W2o and W2 both still set aside the
refutations of unimplied contracts that W0 reads (KREF3, KCONV), so every candidate except W1 reads
the instruction more narrowly than W0 does. **Whether the decision covers overlap-only refutations
(N-REFO) is an open question for the author.** This study does not resolve it. Results report both
lines of the sensitivity table:

| decision rule | predicted pick |
|---|---|
| as registered (B+ in tier 2) | W2o |
| B+ removed, or moved after tier 5 | W2 (its refusals are a subset of W2o's, by `chain_W2o_W2`) |

## 5. Mutants, amended (X2, X3, S6, N5)

Each mutant has a `kill_<name>` theorem.

| mutant | of | killed by |
|---|---|---|
| M-C1: `G` ignores the level | W1 | `[krefE]` admitted at proven, while `krefReq` is false (`required_false`) |
| M-C2/C4: `Serves` replaced by `True` | W1 | K1 and KSUP admitted |
| M-C3: `WR` dropped | W1 | N-ILL admitted |
| M-env: `Serves` → `ServesM .env`, and `G` without the names check | W1 | N-ENV admitted (replaces X3's equivalent mutant; that mutant is recorded as equivalent, by `wit_names_of_serves`) |
| M-B1: `Ref0` dropped | W1 | KREF admitted |
| M-B2: W2's range row requires equal ranges | W2 | KREF admitted |
| W2k: `ImplO` on `Key` (the label) instead of the convention function | W2o | N-LBL admitted |
| M-B+: W2o with range inclusion | W2o | N-REFO admitted. This mutant **is W2** (N5); the kill is `strict_W2o_W2` restated |
| M-overlap: W2o without the overlap conjunct | W2o | N-REFN refused |
| M-envrow: W2 with the env row restored (`Serves` instead of `ServesM .env`) | W2 | N-REFENV admitted |
| M-A1: W1 + `Def0` | W1 | E6 refused; also **`W1_restored_eq_W0`**, an equality |
| M-A2, M-A3: W2 + `Def0`, W2o + `Def0` | W2, W2o | E6 refused. No equality is claimed: **`W2_restored_ne_W0`** and **`W2o_restored_ne_W0`** hold on KREF3 (the ranges differ, and `within 65536` does not imply `within 2`), and the latter also on KCONV (`flip_ne_word`) |
| M-D: the witness's range must equal the ask's | W1 | N-NAR(i) refused while W0 admits |

Vacuity criterion (2) now has a mutant for every property: C1, C2, C3, C4, B, B+, A, D and E (E by
M-env against W0's refusal of N-ENV).

## 6. Decision rule, amended

The tiers are:

1. Safety (C1–C4)
2. B, then B+ (with the sensitivity row of §4)
3. A
4. D, as redefined in §2
5. A proved subset of refusals (§2)
6. Simplicity

W3 is W1 by `W3_iff_W1`. If that theorem fails, W3 is ranked as its own row. W3r is ranked as its
own row.

Predicted outcome:

- W2 stops at tier 2 (B+).
- W0, W5 and W3r stop at tier 3.
- W1 and W2o pass tiers 1–4.
- Tier 5 picks **W2o** by `chain_W1_W2o`.

The pick is research input for the author. It changes nothing in the product.

## 7. Files, checks, theorem names and count (S9, S10, N6, N7)

**Placement** follows `s2set/`: its own Lake package in `weakest/`, with
`weakest/lakefile.toml` (name `evidence-contracts-weakest`, requiring `evidence-contracts` at `..`).

- library `Weakest`: `Weakest/Rules.lean`, `Fixtures.lean`, `Props.lean`, `Table.lean`, under the
  namespace `EvidenceContracts.Weakest`
- `weakest/Axioms.lean`
- `weakest/check.sh` (`root=../../..`, as in `s2set/check.sh`)
- results in `README-WEAKEST.md` at the study root

**`weakest/check.sh`**, in order:

1. Bans in `weakest/` (no `native_decide`, `bv_decide`, line-leading `axiom`, or the word for an
   unfinished proof), as `s2set/check.sh` does.
2. The product is unchanged against `fee578ce`.
3. `PREREG-WEAKEST.md` and every parent file are unchanged against `0437b5e9` (S9; equivalent to
   `1c59aaa2` for the parent files). This amendment is unchanged against the commit that adds it,
   which `README-WEAKEST.md` records.
4. No untracked file in the parent study outside `weakest/` and `README-WEAKEST.md`.
5. `lake build`, compiling no product module, with product `.olean` hashes unchanged (`s2set`'s guard).
6. `check-axioms.py --count 207`, and the list in `Axioms.lean` equals the declared theorems.
7. The negative control. It is written in a `mktemp -d` directory outside the tree and removed by a
   `trap` (precedent `s2set/check.sh` 58–60), so the parent's recursive keyword grep (`check.sh` 15)
   never sees it. It requires the exact `'forged_weakest' depends on axioms: [… sorryAx …]` line, and
   requires `check-axioms.py` to reject it.
8. It then runs `../check.sh` and `../p1a-check.sh` once each, unchanged. Correction to
   pre-registration line 260 (N6): the parent's grep for the keyword is recursive. The parent's
   theorem-list check (`check.sh` 51) is the non-recursive one, and `lake build EvidenceContracts`
   does not build `weakest/`.

**Theorem names and count (S10): 207 in all.** A missing or extra name is a reported deviation.

| family | names | count |
|---|---|---|
| cells | `cell_<ctl>_<rule>`, 20 controls (KREF, KREF2, NLBL, NREFENV, KREF3, KCONV, NREFO, NREFN, E6, E7, Q7D, KF1, KFUN, KSRa, KSRw, NNAR1, NNAR2, NENV, NILL, NMAX) × W0, W1, W2, W2o, W5 | 100 |
| extra cell | `cell_NMAX_W3r` | 1 |
| C4 | `C4_<rule>` | 5 |
| properties | `<P>_<rule>`, or `<P>_<rule>_fails` for a predicted failure, P ∈ {C1, C2, C3, B, Bplus, A, sA, D, E}; D_W0 and E_W0 omitted as reflexive | 43 |
| chain | `chain_*` (4), `strict_*` (4) | 8 |
| structural | `W0_normal`, `W1_restored_eq_W0`, `W2_restored_ne_W0`, `W2o_restored_ne_W0`, `wit_names_of_serves`, `W3_iff_W1`, `W3r_imp_W1`, `strongA_incompatible_Bplus` | 8 |
| classes | `class_<ctl>`, the 14 rows of §3's first table | 14 |
| truth | `truth_E7`, `truth_Q7D`, `truth_NENV`, `truth_NNAR`, `truth_NREFN`, `genuine_NREFO`, `false_NLBL`, `false_NREFENV`, `truth_NMAX` | 9 |
| mutant kills | `kill_<mutant>`, the 13 rows of §5 plus M-A2/M-A3 as two | 14 |
| vacuity | `inst_A`, `inst_B`, `inst_Bplus`, `inst_D`, `inst_E` | 5 |

`kill_MBplus` restates `strict_W2o_W2` and is still counted. M-A2 and M-A3 share a row of §5 but
are two kill theorems. Total: 100 + 1 + 5 + 43 + 8 + 8 + 14 + 9 + 14 + 5 = **207**.

## Re-review response (registered before any build)

- **R1 (W3r).** W3r is reported outside the ranking. Its formula is given in the results as built, and no tier
  is claimed for it; §6's "W3r stops at tier 3" is withdrawn as a prediction. The registered count of 207 is
  unchanged.
- **R2 (three readings of the author's priority).** The sensitivity table has three lines, one per reading of
  「反証を見落とさないことを優先」: every refutation the current rule reads, KREF3 and KCONV included (pick: W1);
  a refutation over an overlapping range (pick: W2o); a refutation of a contract the required one implies
  (pick: W2). Which reading is meant stays the author's question.
- **R3 (N-MAX).** N-MAX's `within 2` record is derived from `mixed_holds` (exact implies within 2) by a lemma
  built in the study; the fixture is not changed.
- **Nits.** The properties are stated as predicates over a generic rule, so that `strongA_incompatible_Bplus`
  is one theorem. The first link of the chain carries the well-formed-range hypothesis explicitly. The
  classes U/L/L′/L″ are stated to depend only on the requirement and the added record under scheme D's ids.
  Check step 3 pins this amendment at the commit that adds this section.
