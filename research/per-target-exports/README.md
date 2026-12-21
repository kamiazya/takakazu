# Trial of per-target exports in `Evidentc.GenerationRequest`

This directory is research. It is the trial, in the sense of the placement policy's section
Incubation, of a change to the module `Evidentc/GenerationRequest.lean` on this branch: exports are
identified per output target. Nothing here is placed, and nothing on `main` builds on it. The
route is 3, a branch of this repository with a draft pull request. The base is
`6e531c70cece6e6f861e179bffc7575d46e41d98`, the module as on the branch that placed it; its tree is the
tree of `main` at `ffff998ced64671ad689bcaca2f32cf1d352cb73`, where #854 placed it, onto which the
trial's commits were moved before they were pushed.

| File | What it is |
| --- | --- |
| `PerTarget.lean` | a neutral two-target fixture (Rust and WESL), 5 accepted cases (L2 is a recorded limit) and the negative controls N1 to N12; its build fails unless each case gives exactly the expected list of violations |
| `Earlier.lean` | the trial of draft pull request #841 (`research/generation-request/Trial.lean` at `b54f31d`), with one mechanical change (N16's list names the target) |
| `Compat.lean` | the theorem that a request whose files all have one target is accepted exactly when the earlier `Valid` holds |
| `mutants.sh` | the mutation check: four mutants of the per-target rules, and a control |
| `PREDICTION.md` | the prediction, written before the module was changed (hash and time below) |
| `PREDICTION-2.md` | the prediction for the second run (ambiguous cross-target links, cases P2 and N11, mutant M4), written before that change |
| `PREDICTION-3.md` | the prediction for case N12 (one contract in two other targets), written before the case was added |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake package of the trial; it requires evidentc at the repository root by path |

## The change

- **Output target.** A file's output target is the extension of its path (`File.target`), so the
  target is stated once, by the path. It names the language of the file, not where its code runs:
  Rust host code may drive a shader's execution, and a `.rs` file is a Rust output whatever it
  drives. A field `target` on `File` was not added: it would state the target a second time, next
  to the suffix, and need a check that the two agree.
- **Logical export.** One logical export is identified by its emitted name and its source; emitted
  to several targets, it is the same name and source in a file of each. No new type: it is derived
  from `Export` as it is.
- **Contract-glue names are unique per target** (`duplicateGlue target name`), not request-wide.
  Invalid duplicates within one target are still rejected.
- **Roles per (export, target).** A role is stated per file, so per target; an enforcer name binds
  within the export's own target first (`boundGlue`), so the role of the glue it binds to is the
  role in that target.
- **Cross-target links.** When the export's target has no contract glue of that name, the name
  binds to the glue of that name in the other targets: a host-side buffer builder enforcing the
  precondition of a shader item is such a link, and it is accepted. A link is *wrong across
  targets* when two emissions of one logical export in different targets both bind enforcers and
  the contracts of those enforcers differ (`enforcerMismatch`): the precondition of a logical
  export is its source's, which does not depend on the target, so glue that enforces another
  contract in one target is not enforcing that export's precondition. Emissions in files of one
  target are not compared, and an emission whose enforcers are not stated is not compared with
  one whose are: its enforcer is missing, not mismatched.
- **Shadowing and ambiguity.** Glue of a name in the export's own target shadows glue of that name
  in every other target (case P2). A name that binds across targets must find its glue in one
  other target only; glue of that name in two or more other targets is rejected
  (`ambiguousEnforcer`, case N11), since the link would not say which enforces the precondition.
  This holds by design even when all that glue names the same contract (case N12): roles may
  differ per target, so it is still not decided which glue guards the precondition. Emit the glue
  in the export's own target, or rename it.

## Known limits (the author's judgement)

- **Direction of a cross-target link.** The module does not check which way a cross-target link
  goes, or data flow: case L2 (WESL glue named as the enforcer of a Rust `api` function) is
  accepted and recorded as such. Whether glue in another target stands between an export and its
  callers is left to the author of the request; the module encodes no execution site and no
  host/device distinction.
- **Extensions.** The target is the extension as written: a mistyped or unknown extension (`.RS`,
  `.wgls`, `.txt`, or none) is a target of its own. A rejection was not added, since it would
  change the result for requests whose files all have one target.

## Pre-registration

| file | sha256 | recorded at (UTC) |
| --- | --- | --- |
| `PREDICTION.md` | `204736245195999dafb6b68b0c0a4e7194c529aeaccef42674e1cfe8744a3083` | 2026-12-21T01:41:44Z |
| `PREDICTION-2.md` | `c02788ef869c6e00a48d0700c04f9098f434bfe36cc06df29091ea82476e648f` | 2026-12-21T01:57:34Z |
| `PREDICTION-3.md` | `56eee34349ca7c9487a55a2bfe040cecbea684981fe7eb2fc76040801100b24b` | 2026-12-21T02:04:46Z |

`PREDICTION.md` was written and recorded before the module was changed and before any file of
this directory was compiled. It was not changed afterwards. `PREDICTION-2.md` was written after an
independent review of the first run (at `9a09140`) and recorded before the rejection of ambiguous
cross-target links was implemented. `PREDICTION-3.md` was written after the re-review of the
second run (at `3b8b217`) and recorded before case N12 was added.

Changes after the record, none to a case or an expected list:

- `PerTarget.lean`: the first build stopped at a parse error in the helper `withExport` (an `if`
  continued on a line of its own), so the cases that use it did not run; it was rewritten with a
  local definition. The cases that ran in that build already gave their expected lists.
- `Compat.lean`: one `simp` call needed `and_assoc`; the statements did not change.
- `mutants.sh`: the expectation for M2 was changed after its first run refuted the prediction
  (below).
- Second run (`PREDICTION-2.md`): the first build of `PerTarget.lean` stopped at a parse error in
  the literals of P2 and N11 (a structure literal continued on a line indented less than its
  brace), before they ran; they were rewritten as two definitions for the same requests. The
  mutation patterns of M3 were adapted to the new last clause of `check`.

## Results

Run on x86_64 Linux with Lean v4.36.0, at the base commit with this branch's changes in the
working tree.

| Prediction | Outcome | Status |
| --- | --- | --- |
| module | `lake build Evidentc.GenerationRequest`: success; the `#guard`s hold, among them the earlier ones with `duplicateGlue "rs" "seed"`, and new ones: one logical export in two targets with the same glue names accepted, a role per target, a shader item bound to Rust glue accepted, the own target's test-only glue rejected for an `api` item though the other target's is `api`, and `enforcerMismatch` | as predicted |
| `PerTarget.lean` | `lake build` here: success; good, P1, L1, L2 give `[]`; N1 to N10 give exactly the lists of `PREDICTION.md` | as predicted; tested on these 14 cases only |
| `Earlier.lean` | the 19 cases of the earlier trial give the lists they gave at `b54f31d`, N16 with the target added | as predicted |
| `Compat.lean` | `valid_iff_old` and `check_eq_nil_iff_old` proven; `#print axioms`: `[propext, Classical.choice, Quot.sound]` each | as predicted |
| mutants M0, M1, M3 | M0: the copy elaborates and both trial files pass. M1: first error in `duplicateGlues_eq_nil_iff`; the trial fails at all 14 cases of `PerTarget.lean` and at N16 of `Earlier.lean`. M3: first error in `check_eq_nil_iff`; the trial fails at exactly N5, N6, N9 | as predicted |
| mutant M2 | first error in `boundGlue_sameTarget`; the trial fails at exactly N4, N6, N9 | **refuted in part**: `PREDICTION.md` predicted that the proof would not kill M2; `boundGlue_sameTarget` states the same-target preference that M2 removes, so it does. The trial cases were as predicted. `mutants.sh` now expects this |
| library suite | `bash tests/library/check.sh --update`: exit 0, 2277 theorems (the base's shards list 2272); only the shard `Evidentc.GenerationRequest.txt` changed: 5 lines added (`duplicateGlues_eq_nil_iff`, `enforcerMismatches_eq_nil_iff`, `boundGlue_spec`, `boundGlue_sameTarget`, `Valid.enforcersAgree`), every axiom standard. Then `bash tests/library/check.sh`: exit 0 | **refuted in part**: three existing lines also changed, the projections `Valid.glueNodup`, `Valid.enforced` and `Valid.apiEnforcedByApi`, from no axiom to `[propext, Classical.choice, Quot.sound]` (their statements now mention `boundGlue` and `glueNamesIn`); the prediction said the shard only gains 5 lines |
| lint | `python3 -I scripts/lint-experiments.py --strict .`: exit 0 | as predicted |

### Second run (`PREDICTION-2.md`), with `ambiguousEnforcer`

| Prediction | Outcome | Status |
| --- | --- | --- |
| module | builds; a new `#guard`: a WGSL `step` whose `seed` is glue in Rust and in WESL gives `[ambiguousEnforcer "gen.wgsl" "step" "seed"]`; new theorem `ambiguousEnforcers_eq_nil_iff`, folded into `Valid` (`enforcerUnambiguous`) and `check_eq_nil_iff` | as predicted |
| `PerTarget.lean` | the 14 earlier cases unchanged; P2 (own-target glue shadows) `[]`; N11 (glue `g` in a Rust and a WESL file, a WGSL `api` export naming `g`) `[ambiguousEnforcer "src/c.wgsl" "X" "g"]` | as predicted; 16 cases |
| `Earlier.lean` | the 19 cases unchanged | as predicted |
| `Compat.lean` | `valid_iff_old`, `check_eq_nil_iff_old` proven again with the new field; standard axioms | as predicted |
| mutants | M0 passes; M1 (now failing at all 16 cases and `Earlier` N16), M2 (N4, N6, N9), M3 (N5, N6, N9) as before; M4 (ambiguity clause removed): first error in `check_eq_nil_iff`, trial fails at exactly N11. 4 of 4 killed by the proof and by the trial | as predicted |
| library suite | `check.sh --update` then `check.sh`: exit 0, 2279 theorems; only the module's shard changed, by 2 lines (`ambiguousEnforcers_eq_nil_iff`, `Valid.enforcerUnambiguous`), standard axioms | as predicted |
| root build, lint | success; exit 0 | as predicted |
| downstream requests | the two downstream requests run before were run again outside this repository against this module, and gave the predicted results | as predicted |

### Third run (`PREDICTION-3.md`)

| Prediction | Outcome | Status |
| --- | --- | --- |
| N12 | glue `seed_lo` of one contract in a Rust and a WESL file, and a WGSL `rng_next` naming it: exactly `[ambiguousEnforcer "src/k.wgsl" "rng_next" "seed_lo"]`; the 16 earlier cases and the 19 of `Earlier.lean` unchanged; `Compat.lean` proven | as predicted |
| mutants | 4 of 4 killed by the proof and by the trial; M1 fails at all 17 cases of `PerTarget.lean` and `Earlier` N16, M4 at N11 and N12, M2 and M3 as before | as predicted |
| library suite | `bash tests/library/check.sh`: exit 0, 2279 theorems, no shard changed (the module changed in its documentation only) | as predicted |

The module imports `Lean` only.

## What the trial does not show

That the extension of a path is the right notion of an output target for every consumer (two
crates or modules of one language share a target here: see the pull request); that an
`enforcedBy` link, within a target or across targets, is right (it is stated, not derived); that
glue of another target really stands between an export and its callers; that a generator consumes
a request (none does).
