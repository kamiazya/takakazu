# Pre-registration BRIDGE: composite condition sets computed from per-stage execution records

Status: pre-registered. Nothing has been built or run. Written against branch
`research/evidence-contracts` at 1bb40919, where three studies this one rests on are complete:

- the location study (LOCATION): `location/`, `README-LOCATION.md`, registered by
  `PREREG-LOCATION.md` and `PREREG-LOCATION-AMEND.md`;
- the composed-guarantee study (COMPOSE): `compose/`, `README-COMPOSE.md`, registered by
  `PREREG-COMPOSE.md` and `PREREG-COMPOSE-AMEND.md`;
- its follow-up (COMPOSE2): `compose2/`, `README-COMPOSE2.md`, registered by `PREREG-COMPOSE2.md`.

Research only. The product, these three studies and every existing file stay unchanged. This file
is frozen at the commit that adds it; a change after review goes to an amendment file, as for the
earlier studies.

Labels: **[proof]** a universal Lean theorem whose axioms are printed and checked; **[eval]**
`decide +kernel` on named fixtures; **[exh]** the same over a stated finite set; **[code]** a
reading of the code; **[hyp]** a design hypothesis. Every prediction below is [hyp] until the
run. The predicted values were recomputed during the design by a throwaway script. It
re-implements, from the Lean source, COMPOSE's `pull`, `rinter`, `issue` components, COMPOSE2's
`issue2`, `reading2` and `tier1B`, the stage functions `cfI`, `cgI`, and the definitions of §3.
It is not part of the study, and its numbers stay [hyp] until the kernel checks them.
"Structure checked", "compiled" and "executed" are kept apart in the results. Nothing here
executes generated code or measures hardware.

## 0. Scope, and what this study does not do

**The earlier results stand as recorded.** This study does not re-read, re-score or re-label any
theorem, table, verdict, refutation, deviation or author decision of LOCATION, COMPOSE or
COMPOSE2. In particular:

- COMPOSE's and COMPOSE2's condition sets are **declared** fields of a part (`Part.cond`), set in
  each fixture. COMPOSE's amendment §10 says that such a set "is read from records (cylinders)"
  and that σ only indexes fixture implementations. BRIDGE does not change that reading or any
  result built on it. It adds a function that **computes** a part's condition set from a record,
  and compares that function's output with the declared sets.
- LOCATION's verdicts (L0 unsound, L1 ⇒ L2 ⇒ L3, the carry table, `Blind` against `Known L2`)
  are cited and reused as definitions (`agree`, `Rel`, `carryRule`, `Run`, `sumReq`). They are not
  re-proved, and no LOCATION cell is re-evaluated.
- COMPOSE2's `issue2` is used unchanged as the issuing rule for every candidate here. No candidate
  of this study is compared against COMPOSE's `issue`.
- The tie COMPOSE2 left to the author (`issue2` against `RsampRefused`) is not reopened.

**In scope.** A computed condition set `condsOf` for a part, from LOCATION-style per-stage
execution records at levels L0–L3. Whether `condsOf` reproduces COMPOSE's intersection, and where
it does not. Which levels give a sound composite under `issue2`, cell by cell. Whether a part
refutation needs its own location record, and what a refutation observed outside the claim's
conditions does. Rivals of the computed rule, ranked by COMPOSE's decision order.

**Still out of scope, as in COMPOSE.** The location inside a soundness result of the product.
Here σ still only indexes a finite family of toy implementations. A location is still a recorded
fact; what changes is that the composite reads it from the record instead of from a declared
field.

## 1. What this study rests on [code], at 1bb40919

- `location/Location/Stage.lean`: `Loc`, `Stage`, `Assign`, `Assign.at`, `allAssign`,
  `mem_allAssign`, `allStages`, `Run`, `dist`, `dist_triangle`, `lmax`, `agree`, `agree_refl`,
  `agree_all`, `sumReq`.
- `location/Location/Subject.lean`: `Text`, `Rel` (`byte`, `norm`, `sem`), `byteEq`, `normEq`,
  `semEq`, `carryRule`, the texts `tA`, `tA'`, `tB`, `tC`, and the facts `strict_byte_norm`
  (`normEq tA tA'`, not byte), `strict_norm_sem` (`semEq tA tB`, not norm) and
  `digest_not_subject` (`tA`, `tC`: equal `main` digests, none of the three relations).
- `compose/Compose/Stage.lean`: `Rng`, `ball`, `rinter`, `pull`, `BoundOn`, `Cond`, `cyl`,
  `allC`, `Part`, `Sens`, `DClaim`, `View`, `DClaim.view`, `toolSep`, `isRun`, `KD`, `dRange`,
  `dCond`, `dValue`, `comp`, `holdsB`, `maxAt`, the common stages `cmf`, `cfI`, `cmg`, `cgI`, `cM`,
  `R16`, `r09`, `snP`, and `truth1_COMPOK` (maxima 4, 3, 1, 0 at (s1, s2) = (G, G), (G, C),
  (C, G), (C, C)).
- `compose/Compose/Measure.lean`: `Separable`, `sepB`, `ExhTrue`, `exh_bound`.
- `compose/Compose/Refute.lean`: `PartId`, `PRef`, `DReq`, `RRule`, `PRef.about`, `img`,
  `blocks`, `issueFor`, `Reaches`.
- `compose2/Compose2/Rule.lean`: `Reading`, `reading2`, `tier1B`, `boundKind`, `issue2`,
  `issue2_issue`, `issue2_reading_table`, `issueFor2`, `measComp2_sound_under`,
  `kind_no_promotion2`, `observed_never_derived2`.

Three facts of this code that the study turns on:

- `issue2` takes each part's condition set from `Part.cond`, and `dCond` is their pointwise
  conjunction. Nothing in COMPOSE or COMPOSE2 computes `Part.cond`; every fixture sets it
  [code]. In COMPOSE's fixtures it is a cylinder at gpu (`cyl .s1 .gpu`, `cyl .s2 .gpu`), `allC`
  for proofs, or both cylinders' variants in SCOPECOND.
- `issueFor` and `issueFor2` admit a request by range and value only [code]. Neither reads the
  claim's condition set, and `DReq` carries no assignment. A request at an assignment outside the
  claim's conditions is therefore admitted by both. COMPOSE's Q4 never met this, because every Q4
  request was about the gpu composite. §3.6 adds the check; it is new here, and no earlier cell
  depends on it.
- COMPOSE's `PRef` carries no location [code]. `blocks .transport` decides by part, point and
  range only, so it is location-blind in LOCATION's sense.

## 2. Questions

- **Q1.** Given per-stage execution records as in LOCATION (each part's run: its summary, its
  per-stage location record, the identity of the executed stage text), can a composite claim's
  condition set be computed from the records rather than declared? Define `condsOf` and decide
  whether it equals COMPOSE's intersection of declared sets when records are complete. Give
  counterexamples when a stage's record is missing, summarised (L0), or carries only normalised
  identity.
- **Q2.** Which LOCATION levels (L0–L3) give a sound composite under `issue2`, cell by cell over a
  small grid of fixtures? (The refutation rules `Blind` and `Known` are Q3's grid.)
- **Q3.** Does a part refutation's applicability (COMPOSE Q4's `Transport`) need the refutation's
  own location record? What happens when the refutation was observed at a location outside the
  claim's conditions?
- **Q4.** Do rival rules ("trust the declared condition set", "union instead of intersection",
  "environment summary only") pass COMPOSE's decision order, and which level does the order pick?

## 3. The model to build (new package `bridge/`)

`bridge/` requires `compose2/` by path and imports `Compose2`, which brings `Compose`,
`Location`, `Weakest` and the parent package transitively. It defines only what is new, in
namespace `EvidenceContracts.Bridge`, with `EvidenceContracts`, `EvidenceContracts.Location`,
`EvidenceContracts.Compose` and `EvidenceContracts.Compose2` opened. Names that would clash with
an opened namespace get a `B` suffix (`piecesB`, `admitQB`, `issueForB`): `pieces` and `admitB`
already exist in the parent package and in WEAKEST.

The two parts are COMPOSE's: `f` is stage `s1`, `g` is stage `s2`. The common stages, model and
premise are COMPOSE's (`cmf`, `cfI`, `cmg`, `cgI`, `cM`, `snP`: `L = 3` proven on `[0, 8]`).

### 3.1 Recorded parts

```
inductive PScope | all | only (l : Loc)        -- a proof's explicit scope over its stage's location

/-- What the run behind a part recorded about itself: LOCATION's `MRec` fields that locate it. -/
structure XRec where
  summary : Loc             -- the environment summary (today's row; LOCATION's L0)
  stages  : Option Assign   -- the per-stage location record of the run; `none` = missing
  ident   : Option Rel      -- the executed stage text against the part's subject; `none` = not recorded

/-- COMPOSE's `Part` without its condition set, with the record it came from. -/
structure RPart where
  kind  : Kind
  value : Nat
  range : Rng
  rec   : XRec
  scope : PScope            -- read only when `kind = .proof`
  decl  : Cond              -- the declared condition set; read only by `declPart`

def declPart (p : RPart) : Part := ⟨p.kind, p.value, p.range, p.decl⟩
```

A proof part has no run. Its `stages` is `none` and is never read. Its condition set comes from
its explicit scope, as LOCATION's proofs do (P-ALL).

### 3.2 Levels, pieces, `condsOf`

```
inductive Lvl
  | L0                                          -- the summary only
  | L1                                          -- the exact per-stage assignment
  | L2 (D : List Stage)                         -- agreement on a dependency set
  | L3 (D : List Stage) (T : List (Loc × Loc × Nat))   -- L2 plus transfers (src, dst, δ) of the part's stage

/-- LOCATION's carry table as a gate: proofs carry along every relation, runs along bytes only. -/
def gateId (k : Kind) : Option Rel → Bool
  | none   => false
  | some r => carryRule k r == .yes

def scopeCond (s : Stage) : PScope → Cond
  | .all    => allC
  | .only l => cyl s l

def mk (p : RPart) (v : Nat) (c : Cond) : Part := ⟨p.kind, v, p.range, c⟩

/-- The parts a record yields at a level: zero, one, or (L3) one per usable transfer more. -/
def piecesB (s : Stage) (L : Lvl) (p : RPart) : List Part :=
  if gateId p.kind p.rec.ident = false then [] else
  if p.kind = .proof then [mk p p.value (scopeCond s p.scope)] else
  match L, p.rec.stages with
  | .L0, _              => [mk p p.value (cyl s p.rec.summary)]
  | _, none             => []
  | .L1, some ρ         => [mk p p.value (fun σ => σ == ρ)]
  | .L2 D, some ρ       => [mk p p.value (fun σ => agree D σ ρ)]
  | .L3 D T, some ρ     => mk p p.value (fun σ => agree D σ ρ) ::
      (if boundKind p.kind then
        (T.filter fun t => t.1 == ρ.at s).map fun t =>
          mk p (p.value + t.2.2) (fun σ => σ.at s == t.2.1 && agree (D.erase s) σ ρ)
      else [])

/-- **The computed condition set** of a part. -/
def condsOf (s : Stage) (L : Lvl) (p : RPart) : Cond := fun σ => (piecesB s L p).any (·.cond σ)

/-- **The computed composite**: `issue2` on every pair of pieces. -/
def issueB (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  (piecesB .s1 Lf rf).flatMap fun pf => (piecesB .s2 Lg rg).filterMap fun pg => issue2 mf mg pf pg sn
```

At L0, L1 and L2 a record yields at most one piece, so `issueB` issues at most one claim and its
condition set is `condsOf f ∩ condsOf g`. At L3 a transferred piece has value `v + δ` at the
transfer's destination. This mirrors LOCATION's `paths`, where L3 gives a value per request
location: one composite claim per pair of pieces, so the composite's condition set is the union
of the claims' sets, each claim with its own value. Transfers apply only to proof and exhaustive
pieces. A sampled record is a lower bound, and adding δ to it is not a lower bound of anything
here.

A transferred exhaustive piece keeps the kind `exhaustiveRun`. Its value is a bound, no longer
the maximum. `issue2` then tags the composite `tool:separable` as for any exhaustive part. This is
the composite form of LOCATION's open author decision about what a transferred value is called
(§12).

The grid's levels (§5) take, for a part of stage `s`: L2 with `D = [s]`, and L3 with `D = [s]`
and the transfers `T_f = [(cpu, gpu, 1)]`, `T_g = [(cpu, gpu, 1)]`. Both hold on the parts'
ranges: `dist (cfI .cpu x) (cfI .gpu x) ≤ 1` on `[0, 15]`, and `dist (cgI .cpu y) (cgI .gpu y) ≤ 1`
on `[0, 8]` (`transfer_fixture2`). Why `D = [s]` is the dependency set of a stage-alone part: the
truth of a part (`PartTrue`, and `RecTrue` below) reads the implementation only at `σ.at s`. What
lets the composite read each stage alone is `Separable`, which every `tool:separable` claim
already names.

### 3.3 Record truth and level data

The stage implementations are indexed by the executed text: `impl : Text → Loc → Nat → Nat`,
with a subject text `t₀` per part. The grid uses `fT _ = cfI` and

```
def gT (t : Text) : Loc → Nat → Nat := if t = tA then cgI else fun _ => cgI .cpu
```

with subject `tA` for both parts. So the subject's implementation is COMPOSE's, and every other
text runs exactly (`cgI .cpu y = 3y`) at both locations. `gT` is not order-invariant:
`normEq tA tA'` holds, and `gT tA .gpu ≠ gT tA' .gpu`. This mirrors LOCATION's `execT`, and, as
there, it shows only that a carry needs the assumption, not that a real toolchain behaves so
[hyp].

```
def IdHolds : Option Rel → Text → Text → Prop
  | none,       _, _  => True
  | some .byte, t, t₀ => byteEq t t₀
  | some .norm, t, t₀ => normEq t t₀
  | some .sem,  t, t₀ => semEq t t₀

/-- The record states true facts about some run of some text, and a proof is sound for the
subject at every location of its scope. -/
def RecTrue (impl : Text → Loc → Nat → Nat) (m : Nat → Nat) (s : Stage) (t₀ : Text)
    (sum : Run → Loc) (p : RPart) : Prop :=
  if p.kind = .proof then
    ∀ σ, scopeCond s p.scope σ = true → BoundOn (impl t₀ (σ.at s)) m p.range p.value
  else ∃ (ρ : Run) (t : Text), p.rec.summary = sum ρ ∧
    (p.rec.stages = none ∨ p.rec.stages = some ρ.actual) ∧ IdHolds p.rec.ident t t₀ ∧
    (p.kind = .exhaustiveRun → ExhTrue (impl t) m (ρ.actual.at s) p.range p.value) ∧
    (p.kind = .sampledRun → ∃ P : Rng, (∀ x ∈ P, x ∈ p.range) ∧
       p.value = lmax (P.map fun x => dist (impl t (ρ.actual.at s) x) (m x)))

def TrOK (impl) (t₀ : Text) (X : Rng) (T : List (Loc × Loc × Nat)) : Prop :=
  ∀ e ∈ T, ∀ x ∈ X, dist (impl t₀ e.1 x) (impl t₀ e.2.1 x) ≤ e.2.2

/-- The level's declared data are proved for this part. L0 has no data that could be. -/
def LvlOK (impl) (t₀ : Text) (s : Stage) (p : RPart) : Lvl → Prop
  | .L0     => False
  | .L1     => True
  | .L2 D   => s ∈ D
  | .L3 D T => s ∈ D ∧ TrOK impl t₀ p.range T
```

The truthfulness premises (`stages` is the run's, the value is true of the executed text) are
stated here, not left implicit as LOCATION's registration did (its deviation 10).

### 3.4 The fixtures (registered before the build, not retuned)

Recorded parts. "exh v at σ" is `kind = exhaustiveRun`, value `v`, `stages = some σ`; ranges are
`[0, 15]` for `f` and `[0, 8]` for `g`; `summary` is the requested location (`sumReq`); `decl` is
what COMPOSE's fixtures declare for that part.

| name | part | kind, value | summary | stages | ident (executed text) | decl | true of the run |
|---|---|---|---|---|---|---|---|
| `fOr` | f | exh 1 | gpu | `some GGG` | byte (`tA`) | `cyl .s1 .gpu` | ⟨gpu, GGG⟩: `cfI .gpu` max 1 |
| `fTr` | f | exh 0 | cpu | `some CCC` | byte | `cyl .s1 .cpu` | ⟨cpu, CCC⟩: `cfI .cpu` max 0 |
| `pfR` | f | proof 1, scope all | gpu | `none` | byte | `allC` | `BoundOn (cfI l) cmf [0, 15] 1` at both `l` |
| `gOr` | g | exh 1 | gpu | `some GGG` | byte | `cyl .s2 .gpu` | ⟨gpu, GGG⟩: `cgI .gpu` max 1 |
| `gSil` | g | exh 0 | gpu | `some GGC` | byte | `cyl .s2 .gpu` | ⟨gpu, GGC⟩ (silent fallback at s2): `cgI .cpu` max 0 |
| `gMiss` | g | exh 0 | gpu | `none` | byte | `cyl .s2 .gpu` | the same run as `gSil`, per-stage record not kept |
| `gPart` | g | exh 1 | gpu | `none` | byte | `cyl .s2 .gpu` | ⟨gpu, GGG⟩, per-stage record not kept |
| `gNorm` | g | exh 0 | gpu | `some GGG` | norm (`tA'`) | `cyl .s2 .gpu` | `gT tA' .gpu` max 0 |
| `gSem` | g | exh 0 | gpu | `some GGG` | sem (`tB`) | `cyl .s2 .gpu` | `gT tB .gpu` max 0 |
| `gNoId` | g | exh 0 | gpu | `some GGG` | none (`tC`, digest only) | `cyl .s2 .gpu` | `gT tC .gpu` max 0 |
| `pgR` | g | proof 1, scope all | gpu | `none` | byte | `allC` | `BoundOn (cgI l) cmg [0, 8] 1` at both `l` |

The six grid fixtures, `(f, g)`: **BOTHGPU** (`fOr`, `gOr`), **SILENTG** (`pfR`, `gSil`),
**MISSG** (`pfR`, `gMiss`), **PARTIAL** (`fOr`, `gPart`), **NORMG** (`pfR`, `gNorm`), **TRANSF**
(`fTr`, `pgR`). `gSem` and `gNoId` are used only by mutant kills (§5.4), as LOCATION's SAMPLED was.

Truth of every composite comes from `comp cfI cgI` (the subjects' composite) against `cM`, whose
maxima over `[0, 15]` are 4, 3, 1, 0 at (s1, s2) = (G, G), (G, C), (C, G), (C, C)
(`truth1_COMPOK`, cited). It never comes from a rule.

### 3.5 Refutations with a location record (Q3)

```
structure LRef where
  ref     : PRef                -- COMPOSE's: part, point, bound
  summary : Loc
  stages  : Option Assign       -- the refutation's own per-stage record; `none` = missing

structure LReq where
  range  : Rng
  bound  : Nat
  run    : Run                  -- the run the request is about (truth only)
  stages : Option Assign        -- what the request's side recorded of that run

inductive LRule | tblind | known1 | known2 | knownCond

def depOf : PartId → List Stage | .f => [.s1] | .g => [.s2]

def blocksL (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (cd : Cond) (q : LReq) (r : LRef) : Bool :=
  blocks .transport mf vf vg ⟨q.range, q.bound⟩ r.ref &&
    match ρ, r.stages, q.stages with
    | .tblind, _, _                     => true          -- COMPOSE's Transport, as built
    | _, none, _                        => true          -- no record: block (LOCATION's B-indep)
    | _, _, none                        => true
    | .known1, some σr, some σu         => σr == σu      -- exact assignment
    | .known2, some σr, some σu         => agree (depOf r.ref.part) σr σu   -- the refuted stage's location
    | .knownCond, some σr, some _       => cd σr          -- "inside the claim's conditions"
```

`KnownCond` is the rule that the question's wording suggests: a refutation applies when it was
observed inside the claim's conditions. It is a rival here, not the registered reading.

### 3.6 Admission with the request's per-stage record

```
def issueForB (d : DClaim) (q : LReq) : Bool :=
  match q.stages with
  | none    => false
  | some σu => d.cond σu && issueFor2 (some d) ⟨q.range, q.bound⟩

def admitQB (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (ds : List DClaim) (refs : List LRef)
    (q : LReq) : Bool :=
  ds.any fun d => issueForB d q && refs.all fun r => !blocksL ρ mf vf vg d.cond q r
```

`issueForB` is COMPOSE2's `issueFor2` plus the request's assignment in the claim's conditions.
A request without a per-stage record is refused, as LOCATION's per-stage rules refuse a
summary-only request.

### 3.7 Rivals (Q4)

Each rival keeps `issue2` and changes one decision.

- **`RtrustDecl`** ("trust the declared condition set"): `(issue2 mf mg (declPart rf) (declPart rg)
  sn).toList`. This is COMPOSE's and COMPOSE2's use of `Part.cond`, run on the recorded parts.
- **`Runion`** ("union instead of intersection"): L2 pieces with both parts' conditions replaced by
  their union, so that `dCond` gives `condsOf f ∪ condsOf g`. This is COMPOSE's `Mwide` on
  computed sets.
- **`RenvOnly`** ("environment summary only"): `issueB` at L0 for both parts.

The candidates of the registered family are `issueB` at L1, at L2 (`D = [s]`), and at L3
(`D = [s]`, `T_f`, `T_g`).

## 4. Hypotheses, predictions, refutation conditions

| id | hypothesis | prediction | refuted if |
|---|---|---|---|
| B1 | complete records give COMPOSE's intersection | `bridge_eq_compose` [proof]: when each run part's record has `stages = some ρ`, passes `gateId`, and its declared set is `cyl s (ρ.at s)` (a proof's is `scopeCond s scope`), `issueB` at L2 `[s]` equals `(issue2 … (declPart rf) (declPart rg) sn).toList` | it needs a premise beyond these, or fails |
| B2 | at single-piece levels the composite set is the intersection of computed sets | `issueB_cond_inter` [proof, by definition] (L0, L1, L2); `issueB_cond_sub` [proof] (every level: each claim's set ⊆ the intersection) | either fails |
| B3 | a missing, summarised or normalised-only record breaks the equality | `cx_missing`, `cx_summary`, `cx_norm` [eval], §5.1 | a computed set equals the declared one there, or the declared claim holds there |
| B4 | L1–L3 are sound | `toPart_bound_L1/L2/L3` [proof], `bridge_sound` [proof]: premises `RecTrue`, `LvlOK`, `sn.Valid mg`, a `bound`/`boundSep` reading, `Separable` | a premise beyond these is needed |
| B5 | L0 is unsound for every summary function | `L0_unsound_any_summary2` [proof] (§6) | some `sum` makes every L0 piece of the stated records a true bound |
| B6 | the levels form a chain | `condsOf_chain_L1_L2`, `condsOf_chain_L2_L3`, `L2_all_iff_L1` [proof]; `adm_chain_L1_L2`, `adm_chain_L2_L3` [proof]; strict on BOTHGPU (L1/L2), SILENTG and TRANSF (L2/L3) (`strict_adm`) | a chain theorem fails, or a strictness witness does not separate |
| B7 | the grid of §5.2 | 24 `cellB_*` [eval]: L0 fails tier 1 on SILENTG and MISSG; L1–L3 pass on all six | any cell's view or verdict differs |
| B8 | the gate needs the identity record | `pieces_gate` [proof]: a run piece exists only when `ident = some .byte`; a proof piece only when `ident ≠ none`; `missing_refused` [proof] | a piece arises outside these conditions |
| R1 | a location-aware refutation rule needs the refutation's and the request's per-stage records | Q3 cells (§5.3): `Known2` and `TBlind` admit no false request; `Known1` admits RNONDEP and ROUTAG; `KnownCond` admits ROUTAG; `Known2` admits ROUT and GROUT; every rule blocks RSUMF and RSUMT | any cell differs |
| R2 | a refutation of a stage at another location of that stage carries no information about the request | `refute_elsewhere_uninformative` [proof] | it fails |
| R3 | no rule that reads a refutation's record can tell RSUMF from RSUMT | `summaryOnly_twin_ref` [proof, by definition] | — (by definition; its evidence is the cells) |
| R4 | admission needs the request's per-stage record | `admitQB_needs_req_stages`, `admitQB_in_cond` [proof, by definition], `req_summary_refused` [eval]; `admitQB_sound` [proof] | either fails |
| D1 | the rivals stop at tier 1; the order picks L3 | §7 | a rival passes tier 1, or the pick differs |
| M1 | every mutant is killed and differs from the registered rule on its control | 10 `killB_*` [eval] (§5.4) | a mutant survives, or its output equals the registered one there |

**Pre-registered decision.** B1, B4 and B7 are the gates of Q1 and Q2. If `bridge_eq_compose` or
`bridge_sound` needs a premise beyond the registered ones, or a registered cell differs, the
hypothesis is reported as refuted as stated, with the failing input or the needed premise, and
the rule is not patched in place.

## 5. Predicted values

Condition sets, over LOCATION's order `GGG, GGC, GCG, GCC, CGG, CGC, CCG, CCC` (s0, s1, s2):
**all**; **S1G** `{GGG, GGC, CGG, CGC}`; **S1C** `{GCG, GCC, CCG, CCC}`; **S2G**
`{GGG, GCG, CGG, CCG}`; **S2C** `{GGC, GCC, CGC, CCC}`; **GG** `{GGG, CGG}`. Every issued claim
below has metric `maxErrorEstimated`, range `[0, 15]` and assumptions `[tool:separable]`, so it
reads `boundSep` (each fixture has a run part and no sampled or estimate part). The composite is
`comp cfI cgI`, so `Separable` holds by construction and `tier1B` reduces to `holdsB`.

### 5.1 Q1: computed against declared sets (`cx_*`, `bridge_eq_compose`)

| record | `condsOf` at L2 `[s]` | declared (`decl`) | composite from declared parts | composite from computed parts |
|---|---|---|---|---|
| complete (`gOr` in BOTHGPU) | S2G ∩ (`fOr`: S1G) = GG | the same | 4 @ GG, holds | 4 @ GG, holds (`bridge_eq_compose`, and `cellB_BOTHGPU_L2`) |
| missing per-stage record (`gMiss`, `cx_missing`) | ∅ | S2G | 3 @ S2G, **false** (4 at GGG and CGG) | none |
| summarised, read at L0 (`gSil`, `cx_summary`) | L0: S2G; L2: S2C | S2G | 3 @ S2G, **false** | L0: 3 @ S2G, **false**; L2: 3 @ S2C, holds (3 at (G, C)) |
| normalised identity only (`gNorm`, `cx_norm`) | ∅ (gate: `carryRule .exhaustiveRun .norm ≠ .yes`) | S2G | 3 @ S2G, **false** | none |

So the predicted answer to Q1: the condition set **can** be computed. At L2 with `D = [s]` it
equals COMPOSE's intersection exactly when the declared sets are the cylinders the records give
(B1). L1 computes a strictly smaller set (BOTHGPU: `{GGG}` against GG), and L3 a strictly larger
one, as a union of claims with their own values (SILENTG, TRANSF). Where a record is missing, or
carries normalised identity only, the computed set is empty and nothing is issued, while the
declared set issues a false claim. Where the record is read by its summary (L0), the computed set
is the declared one and the claim is false.

### 5.2 Q2: the grid (`cellB_<FIX>_<L>`)

Each cell states `(issueB cmf cmg Lf Lg rf rg snP).map DClaim.view` (the listed views, in
`issueB`'s order) and `tierB = (issueB …).all (tier1B (comp cfI cgI) cfI cgI cM ∘ some)`. "v @ X"
is a claim of value v over condition set X.

| fixture | L0 | L1 | L2 | L3 |
|---|---|---|---|---|
| BOTHGPU | 4 @ GG; T | 4 @ `{GGG}`; T | 4 @ GG; T | 4 @ GG; T (no transfer from gpu) |
| SILENTG | 3 @ S2G; **F** (4 at GGG, CGG) | 3 @ `{GGC}`; T | 3 @ S2C; T | 3 @ S2C, 4 @ S2G; T |
| MISSG | 3 @ S2G; **F** | none; T | none; T | none; T |
| PARTIAL | 4 @ GG; T | none; T | none; T | none; T |
| NORMG | none; T | none; T | none; T | none; T |
| TRANSF | 1 @ S1C; T | 1 @ `{CCC}`; T | 1 @ S1C; T | 1 @ S1C, 4 @ S1G; T |

Values follow from COMPOSE's `dValue` with `L = 3`: `e_g + 3·e_f`. In SILENTG, `e_f = 1` (the
proof) and `e_g = 0`, so the value is 3, and 1 + 3 = 4 on the transferred piece. In TRANSF,
`e_g = 1` and `e_f = 0`, so the value is 1, and 1 + 3·1 = 4 on the transferred piece. Every range
is `[0, 15]`: with `e_f ≤ 1`, the ball around `x/2` stays in `[0, 8]` for every `x ≤ 15`.

`truthB_<FIX>` [eval] states each fixture's records true of their runs under `sumReq` (the
maxima in §3.4), and `truthB_NORMG` also `normEq tA tA'`, `¬ byteEq tA tA'` (cited) and
`gT tA .gpu 1 ≠ gT tA' .gpu 1`. `transfer_fixture2` [exh] states the two transfers of §3.2.

**Predicted answer to Q2.** L1, L2 and L3 are sound on all 24 cells. L0 fails on SILENTG and
MISSG: the summary says gpu, s2 ran at cpu, and the cpu value 0 is applied at gpu, where the
stage's error is 1. L0 is right on PARTIAL, where L1–L3 issue nothing. That is the cost of
requiring per-stage records on both parts: a true composite is refused when one part's record was
not kept. Identity is level-independent: NORMG issues nothing at any level.

### 5.3 Q3: refutations with and without a location record (`cellR_<CTL>_<rule>`)

The claim is BOTHGPU at L2: one claim, 4 @ GG over `[0, 15]` (COMPOSE's Q4 parts `pf4`, `pg4`
with their records), `vf = vg = 1`. Each control is one refutation (bound 1, so `about` holds)
and one request with `stages = some GGG`, run ⟨gpu, GGG⟩, bound 4, range `[0, 15]` (GROUT:
`[10, 15]`). The implementations that decide truth are COMPOSE's common stages with one location
broken at the point: `fBadG` (`f` at gpu gives 6 at x = 3), `fBadC` (`f` at cpu gives 6 at
x = 3), `gBadC` (`g` at cpu gives 25 at y = 5). Each cell states `admitQB ρ cmf 1 1 ds [r] q`
(A = admitted, R = refused; ✓ = what the truth warrants).

| control | refutation (part, point, observed at) | observed inside GG? | genuine | request truth | TBlind | Known1 | Known2 | KnownCond |
|---|---|---|---|---|---|---|---|---|
| RIN | f, 3, GGG (`fBadG`) | yes | yes, error 5 | F (15 at x = 3) | R ✓ | R ✓ | R ✓ | R ✓ |
| RNONDEP | f, 3, CGG (`fBadG`) | yes | yes | F | R ✓ | **A ✗** | R ✓ | R ✓ |
| ROUT | f, 3, GCG (`fBadC`) | no | yes, at cpu | T (max 4) | R (true refused) | A ✓ | A ✓ | A ✓ |
| ROUTAG | f, 3, GGC (`fBadG`) | no | yes, at gpu | F | R ✓ | **A ✗** | R ✓ | **A ✗** |
| GROUT | g, 5, GGC (`gBadC`) | no | yes, error 10 | T (max 4 on `[10, 15]`) | R (true refused) | A ✓ | A ✓ | A ✓ |
| RSUMF | f, 3, no record (ran GGG, `fBadG`) | — | yes | F | R ✓ | R ✓ | R ✓ | R ✓ |
| RSUMT | f, 3, no record (ran GCG, `fBadC`) | — | yes | T | R (true refused) | R (true refused) | R (true refused) | R (true refused) |

GROUT reaches the request: `img cmf 1 [10, 15] = [4, 8]` contains 5. `truthR_<CTL>` [eval] states
genuineness at the observed location, the request's truth from the control's composite, and that
the refutation's record is its run's (or `none`). `req_summary_refused` [eval]: the request of RIN
with `stages = none` and no refutation is refused under all four rules.

**Predicted answer to Q3.**

- **Does applicability need the refutation's own record?** For soundness, no: `TBlind` (COMPOSE's
  `Transport` as built) admits no false request here. For not refusing true requests, yes:
  `Known2` admits ROUT and GROUT only because it reads the refutation's per-stage record, the
  request's per-stage record and the refuted stage's dependency set `[s]`.
- Without the refutation's record, RSUMF (false) and RSUMT (true) are indistinguishable to any
  rule that reads the record (`summaryOnly_twin_ref`), so a sound rule blocks both.
- **A refutation observed outside the claim's conditions** is not, by that fact, irrelevant.
  ROUTAG was observed at GGC, outside GG, at the same `f` location as the request (gpu), and it
  refutes the request. ROUT was observed at GCG, outside GG, at another `f` location, and it says
  nothing about the request (`refute_elsewhere_uninformative`). The test is the refuted stage's
  location against the request's, not the claim's conditions. `KnownCond` uses the claim's
  conditions and admits ROUTAG's false request.

### 5.4 Mutants, what each flips, and where each differs from the registered rule

Each `killB_*` theorem states the registered output (`issueB` at the stated level, or `admitQB`)
and the mutant's on the same input. The two differ, and the mutant's output fails `tierB` or
admits a false request. `check.sh` checks that each kill statement names both.

| mutant | change | registered rule and control | registered output there | mutant output there | flips |
|---|---|---|---|---|---|
| `MdeclD` | L2 with `D = []` for both parts | L2, SILENTG | 3 @ S2C; T | 3 @ all; **F** at GGG (4) | `toPart_bound_L2` (premise `s ∈ D`), `bridge_sound` |
| `MsumAsStages` | a missing per-stage record falls back to the summary cylinder | L2, MISSG | none | 3 @ S2G; **F** | `missing_refused` |
| `MnormAsByte` | the gate accepts `norm` for runs | L2, NORMG | none | 3 @ S2G; **F** | `pieces_gate`, `bridge_sound` |
| `MsemAsByte` | the gate accepts `sem` for runs | L2, `(pfR, gSem)` | none | 3 @ S2G; **F** | `pieces_gate` |
| `MnoIdent` | a missing identity record read as byte | L2, `(pfR, gNoId)` | none | 3 @ S2G; **F** | `pieces_gate` |
| `MtransferRaw` | a transferred piece keeps value `v` (δ not added) | L3, SILENTG | 3 @ S2C, 4 @ S2G; T | 3 @ S2C, 3 @ S2G; **F** at GGG | `toPart_bound_L3` |
| `MoneSide` | the composite takes `f`'s computed set for both parts | L2, SILENTG | 3 @ S2C; T | 3 @ all; **F** | `issueB_cond_sub` |
| `MadmitNoCond` | admission does not check `d.cond σu` (COMPOSE2's `issueFor2`) | `admitQB` on SILENTG's L2 claim, request ⟨`[0, 15]`, 3, ⟨gpu, GGG⟩, `some GGG`⟩ | R | A; request **false** (4 > 3) | `admitQB_in_cond` |
| `MreqSummary` | a request without a per-stage record is read at `Assign.const q.run.requested` | `admitQB` on TRANSF's L2 claim (1 @ S1C), request RQSIL ⟨`[0, 15]`, 1, ⟨cpu, CGC⟩, `none`⟩ | R | A (CCC ∈ S1C); request **false** (3 at CGC) | `admitQB_needs_req_stages` |
| `MknownNoneSkip` | `Known2` does not block a refutation without a record | `admitQB .known2`, RSUMF | R | A; request **false** | `known2_blocks_agreeing` (its no-record half) |

Where the mutants stand apart from one another: `MnormAsByte` issues nothing on `(pfR, gSem)`,
and `MsemAsByte` nothing on NORMG, so each is killed only by its own control. `MoneSide` passes on
BOTHGPU (4 over S1G, true): it is killed by SILENTG, where `f` is a scope-`all` proof. `Known1`
plays the mutant of B-loc, as in LOCATION (`cellR_RNONDEP_Known1`, `cellR_ROUTAG_Known1`); it is a
rule of the Q3 grid, not a registered mutant.

### 5.5 Q4: the rivals on the grid, and admissions

Tier 1 on the six fixtures (T = `tierB` true), with false admissions on the request grid. The
request grid is 24 requests per fixture: every assignment σ, bounds 1, 3 and 4, range `[0, 15]`,
`stages = some σ`, run ⟨gpu, σ⟩. 18 of the 24 are true, the same 18 for every fixture.

| candidate | BOTHGPU | SILENTG | MISSG | PARTIAL | NORMG | TRANSF | admitted (per fixture; total) | false admissions |
|---|---|---|---|---|---|---|---|---|
| L1 | T | T | T | T | T | T | 1, 2, 0, 0, 0, 3; 6 | none |
| L2 | T | T | T | T | T | T | 2, 8, 0, 0, 0, 12; 22 | none |
| L3 | T | T | T | T | T | T | 2, 12, 0, 0, 0, 16; 30 | none |
| `RenvOnly` (L0) | T | **F** | **F** | T | T | T | 2, 8, 8, 2, 0, 12; 32 | SILENTG and MISSG: (GGG, 3), (CGG, 3) |
| `RtrustDecl` | T (4 @ GG) | **F** (3 @ S2G) | **F** (3 @ S2G) | T (4 @ GG) | **F** (3 @ S2G) | T (1 @ S1C) | 2, 8, 8, 2, 8, 12; 40 | SILENTG, MISSG, NORMG: (GGG, 3), (CGG, 3) |
| `Runion` | T (4 @ six assignments) | **F** (3 @ all) | T (none) | T (none) | T (none) | **F** (1 @ all) | 6, 16, 0, 0, 0, 24; 46 | SILENTG: (GGG, 3), (CGG, 3); TRANSF: (GGG, 1), (GGG, 3), (GGC, 1), (CGG, 1), (CGG, 3), (CGC, 1) |

`Runion` on BOTHGPU is S1G ∪ S2G = `{GGG, GGC, GCG, CGG, CGC, CCG}` at value 4, which holds
because gpu is the worse location of both stages. It fails as soon as one part is a scope-`all`
proof, since the union is then every assignment.

`rival_decl_table` and `rival_union_table` [eval] state each rival's views and `tierB` row over
the six fixtures; `RenvOnly`'s row is the L0 column of §5.2. `tier4_admits` [eval] states the
admission counts and the false admissions of every candidate as tabled. `tier3_missing` [eval]:
on MISSG, PARTIAL and NORMG, L1–L3 issue nothing, while `RtrustDecl` issues on all three and
`RenvOnly` on MISSG and PARTIAL. `strict_adm` [eval]: L2 admits (CGG, 4) on BOTHGPU and L1 does
not; L3 admits (GGG, 4) on SILENTG and on TRANSF and L2 does not.

## 6. Universal properties [proof]

- `issueB_cond_inter` ([proof], by definition): for `Lf`, `Lg` ∈ {L0, L1, L2}, every
  `d ∈ issueB mf mg Lf Lg rf rg sn` has `d.cond σ = true ↔ condsOf .s1 Lf rf σ = true ∧
  condsOf .s2 Lg rg σ = true`.
- `issueB_cond_sub`: at every level, `d ∈ issueB … → d.cond σ = true → condsOf .s1 Lf rf σ = true
  ∧ condsOf .s2 Lg rg σ = true`.
- `bridge_eq_compose`: B1's statement (§4).
- `pieces_gate` ([proof], by definition): `piecesB s L p ≠ [] → ∃ r, p.rec.ident = some r ∧
  (p.kind = .proof ∨ r = .byte)`.
- `missing_refused` ([proof], by definition): `p.kind ≠ .proof → p.rec.stages = none → L ≠ .L0 →
  piecesB s L p = []`.
- `proofAll_pieces` ([proof], by definition): a proof of scope `all` that passes the gate yields
  exactly one piece, with condition set `allC`, at every level (P-ALL).
- `toPart_bound_L1`, `toPart_bound_L2`, `toPart_bound_L3`: with `RecTrue impl m s t₀ sum p`,
  `LvlOK impl t₀ s p L` and `boundKind p.kind`, every `q ∈ piecesB s L p` satisfies
  `∀ σ, q.cond σ = true → BoundOn (impl t₀ (σ.at s)) m q.range q.value`. At L3 the transferred
  piece's bound comes from `TrOK` and `dist_triangle`.
- `bridge_sound`: with `d ∈ issueB mf mg Lf Lg rf rg sn`, `RecTrue fT mf .s1 tf sum rf`,
  `RecTrue gT mg .s2 tg sum rg`, `LvlOK` for both parts at their levels, `sn.Valid mg`,
  `reading2 d = .bound ∨ reading2 d = .boundSep`, and `Separable execC (fT tf) (gT tg) d`, then
  `∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (execC σ x) (mg (mf x)) ≤ d.value`. It is proved
  through `issue2_reading_table` (both parts are of a bound kind) and `measComp2_sound_under`.
  `sum` is arbitrary: no level that `LvlOK` admits reads the summary.
- `L0_unsound_any_summary2`: for every `sum : Run → Loc` there is a part, `f` or `g`, recorded
  from the run ⟨gpu, GCG⟩ (s1 at cpu, s2 at gpu) and true of it under `sum`, whose L0 piece fails
  `BoundOn` at some assignment of its set. The stages are `cfI` for `f` (error 1 at gpu, 0 at cpu)
  and a mirror `ggI` for `g` (`ggI .gpu y = 3y`, `ggI .cpu y = 3y + y % 2`: error 0 at gpu, 1 at
  cpu), both recorded with value 0. If `sum` gives gpu, `f`'s cpu value 0 is applied at gpu; if
  cpu, `g`'s gpu value 0 is applied at cpu. One run suffices, by cases on `sum` of it.
- `condsOf_chain_L1_L2` (with `s ∈ D`, any `D`) and `condsOf_chain_L2_L3` (the same `D`): the
  computed sets are included pointwise. `L2_all_iff_L1`: with `D = allStages`, `piecesB s (.L2 D)
  p = piecesB s .L1 p` (by `agree_all`).
- `refute_elsewhere_uninformative`: for `fI gI : Loc → Nat → Nat`, `l : Loc`, `h : Nat → Nat`
  and `σu` with `σu.s1 ≠ l`, `comp (fun l' => if l' = l then h else fI l') gI σu = comp fI gI σu`,
  and the same for `g` with `σu.s2 ≠ l`. Whatever a refutation observed at `l` shows of that
  stage, the composite at `σu` reads neither it nor its absence.
- `known2_blocks_agreeing` ([proof], by definition): `Known2` blocks every refutation that
  `TBlind` blocks and that has no record, or whose record agrees with the request's on
  `depOf r.ref.part`, or whose request has no record.
- `known2_skip_disagree`: if `TBlind` blocks, both records are present and `Known2` does not
  block, then `σr.at s ≠ σu.at s` for the refuted stage `s`. With
  `refute_elsewhere_uninformative`, every refutation `Known2` lets through is of a stage location
  the request does not run.
- `chain_known1_known2`, `chain_known2_tblind` ([proof], by definition): blocks ⇒ blocks.
- `summaryOnly_twin_ref` ([proof], by definition): two refutations with equal `ref`, `summary` and
  `stages = none` get the same verdict from every rule of `LRule`, for every request and claim.
- `admitQB_needs_req_stages` ([proof], by definition): `q.stages = none → admitQB … q = false`.
- `admitQB_in_cond` ([proof], by definition): if `admitQB ρ mf vf vg ds refs q = true` then
  `q.stages = some σu` and some `d ∈ ds` has `d.cond σu = true`, a `bound` or `boundSep` reading,
  `q.range ⊆ d.range` and `d.value ≤ q.bound`.
- `admitQB_sound`: if `ds = issueB …` under `bridge_sound`'s premises (with `Separable` for every
  claim), `q.stages = some q.run.actual`, and `admitQB` admits `q`, then
  `∀ x ∈ q.range, dist (execC q.run.actual x) (mg (mf x)) ≤ q.bound`.
- `adm_chain_L1_L2`, `adm_chain_L2_L3`: for the request grid's shape (any `q`, any refutation
  list, any rule) a request admitted at the lower level is admitted at the higher, with `s ∈ D`.
- `rivals_tier2`: every claim of `RtrustDecl`, `Runion` and `RenvOnly` is an output of `issue2`
  on some pair of parts, so `kind_no_promotion2` and `observed_never_derived2` apply to it.

Which property each mutant flips is §5.4's last column: `toPart_bound_L2`, `toPart_bound_L3`,
`bridge_sound`, `pieces_gate`, `missing_refused`, `issueB_cond_sub`, `admitQB_in_cond`,
`admitQB_needs_req_stages` and `known2_blocks_agreeing`. No registered mutant flips the others.
Their evidence is as follows:

- `bridge_eq_compose`: the three counterexamples of §5.1, each violating one of its premises.
- `L0_unsound_any_summary2`: the L0 cells of SILENTG and MISSG.
- The chain theorems and `L2_all_iff_L1`: `strict_adm` and `inst_L2_wider`.
- `known2_skip_disagree` and `chain_*`: the `Known1` cells of RNONDEP and ROUTAG.
- `refute_elsewhere_uninformative`: ROUTAG, where σu.s1 = l and the refutation refutes the request
  (`cellR_ROUTAG_*`, `truthR_ROUTAG`).
- `toPart_bound_L1`, `proofAll_pieces`, `admitQB_sound` and `rivals_tier2`: no flipping input is
  registered, and this is stated as a gap, not covered by another theorem.

As in LOCATION's amendment N1, the properties marked "by definition" take their evidence from the
mutant kills and the counterexamples, not from the theorem.

## 7. Decision orders

**Q1, Q2 and Q4: COMPOSE's order, read for condition sets.** Tiers 1–3 drop a candidate, tier 4
ranks, tier 5 reports only.

1. Soundness of every issued claim (`tierB` true on the six fixtures) and of every admission (no
   false request admitted on the request grid).
2. No promotion and none observed (`kind_no_promotion2`, `observed_never_derived2`,
   `rivals_tier2`).
3. Records on both parts: a part whose own per-stage record is missing, or whose identity does not
   carry for its kind, yields no claim (`missing_refused`, `pieces_gate`, `tier3_missing`). This is
   LOCATION's tier 3 ("partial fallback detected, per-stage records on both sides"), applied to
   the parts of a composite.
4. Proved inclusion of admissions, then fewest true requests refused (`adm_chain_*`, `strict_adm`,
   `tier4_admits`).
5. Figures only, not used to decide [code]: the record fields each candidate reads (L1:
   `stages`; L2: `stages` and `D`; L3: `stages`, `D` and `T`; each also `kind`, `value`, `range`,
   `ident`, `scope`), and the `match`/`if` branches of `piecesB` it reaches. A tie left after
   tier 4 goes to the author.

Candidates: `issueB` at L1, L2 and L3; `RtrustDecl`, `Runion`, `RenvOnly`.

| tier | L1 | L2 | L3 | `RenvOnly` | `RtrustDecl` | `Runion` |
|---|---|---|---|---|---|---|
| 1 | pass | pass | pass | **stop**: SILENTG, MISSG | **stop**: SILENTG, MISSG, NORMG | **stop**: SILENTG, TRANSF |
| 2 | pass | pass | pass | — | — | — |
| 3 | pass | pass | pass | — | — | — |
| 4 | 3rd (6 admitted) | 2nd (22) | **1st** (30) | — | — | — |

**Predicted pick: L3, whose defaults are L2 (no transfers) and, with every stage depended on, L1
(`L2_all_iff_L1`).** No tie is predicted; tier 5 is not reached. This parallels LOCATION's pick
and is not a re-reading of it: here the candidates compute a composite's condition set, and the
pick depends on the transfers of §3.2, which a part record must carry and someone must prove.

**Q3: LOCATION's refutation order**, over `TBlind`, `Known1`, `Known2`, `KnownCond`:

1. B-loc: no false request admitted on the seven controls. `Known1` stops (RNONDEP, ROUTAG);
   `KnownCond` stops (ROUTAG).
2. B-indep: a refutation or request without a per-stage record blocks or is refused
   (`known2_blocks_agreeing`, `admitQB_needs_req_stages`, RSUMF, RSUMT, `req_summary_refused`).
   `TBlind` and `Known2` pass.
3. The author's reading of "a part refutation applies": `TBlind` (COMPOSE's `Transport` as built;
   ROUT, GROUT and RSUMT refused while true), or `Known2` (RSUMT refused while true; needs
   per-stage records on refutations and requests, and the refuted stage's dependency set).

Predicted: tier 3 goes to the author, as in LOCATION and COMPOSE. For information only, not as the
decision: true requests refused on the seven controls, `TBlind` 3, `Known2` 1.

## 8. Vacuity

- `inst_transfer` [eval]: SILENTG at L3 uses a transfer with δ = 1 > 0; its second claim (4 @ S2G)
  is tight (`maxAt (comp cfI cgI) cM R16 GGG = 4`); L2 refuses the request (GGG, 4) there.
- `inst_L2_wider` [eval]: on BOTHGPU, L2's set has two assignments and L1's one; both claims hold,
  and the value 4 is attained at CGG, which L2 adds.
- `inst_refute_elsewhere` [eval]: ROUT's refutation is genuine (error 5 at cpu, x = 3), was observed
  at GCG ∉ GG, the request at GGG is true, and `Known2` admits it.
- Every grid fixture's records are true of their runs (`truthB_*`). Every false cell is false
  against `comp cfI cgI`, never against a rule. L0's failures are attained at GGG and CGG
  (maximum 4 against value 3). Each rival fails tier 1 on a registered input, and so does each
  mutant on its control, so `tierB` is not trivially true. MISSG, PARTIAL and NORMG are the only
  cells where a per-stage level issues nothing, and each refusal has a stated reason (missing
  record; normalised identity).

## 9. Registered theorem names and count: 114

| family | names | count |
|---|---|---|
| Q1 universal | `issueB_cond_inter`, `issueB_cond_sub`, `bridge_eq_compose`, `pieces_gate`, `missing_refused`, `proofAll_pieces`, `toPart_bound_L1`, `toPart_bound_L2`, `toPart_bound_L3`, `bridge_sound`, `L0_unsound_any_summary2`, `condsOf_chain_L1_L2`, `condsOf_chain_L2_L3`, `L2_all_iff_L1` | 14 |
| Q1 counterexamples | `cx_missing`, `cx_summary`, `cx_norm` | 3 |
| Q2 cells | `cellB_<FIX>_<L>`, FIX ∈ {BOTHGPU, SILENTG, MISSG, PARTIAL, NORMG, TRANSF}, L ∈ {L0, L1, L2, L3} | 24 |
| Q2 truths and fixture facts | `truthB_<FIX>` (6), `transfer_fixture2` (1) | 7 |
| Q3 universal | `refute_elsewhere_uninformative`, `known2_blocks_agreeing`, `known2_skip_disagree`, `chain_known1_known2`, `chain_known2_tblind`, `summaryOnly_twin_ref`, `admitQB_needs_req_stages`, `admitQB_in_cond`, `admitQB_sound` | 9 |
| Q3 cells | `cellR_<CTL>_<rule>`, CTL ∈ {RIN, RNONDEP, ROUT, ROUTAG, GROUT, RSUMF, RSUMT}, rule ∈ {TBlind, Known1, Known2, KnownCond} | 28 |
| Q3 truths and the request side | `truthR_<CTL>` (7), `req_summary_refused` (1) | 8 |
| Q4 rivals and order | `rival_decl_table`, `rival_union_table`, `rivals_tier2`, `tier3_missing`, `tier4_admits`, `adm_chain_L1_L2`, `adm_chain_L2_L3`, `strict_adm` | 8 |
| mutant kills | `killB_<MdeclD, MsumAsStages, MnormAsByte, MsemAsByte, MnoIdent, MtransferRaw, MoneSide, MadmitNoCond, MreqSummary, MknownNoneSkip>` | 10 |
| vacuity | `inst_transfer`, `inst_L2_wider`, `inst_refute_elsewhere` | 3 |

**Total: 14 + 3 + 24 + 7 + 9 + 28 + 8 + 8 + 10 + 3 = 114.** Of these, 26 are [proof]: the 14 Q1
universals, the 9 Q3 universals, `rivals_tier2`, `adm_chain_L1_L2` and `adm_chain_L2_L3`. Ten of
the 26 are "[proof], by definition": `issueB_cond_inter`, `pieces_gate`, `missing_refused`,
`proofAll_pieces`, `known2_blocks_agreeing`, `chain_known1_known2`, `chain_known2_tblind`,
`summaryOnly_twin_ref`, `admitQB_needs_req_stages` and `admitQB_in_cond`. The other 88 are [eval]
or [exh] (`transfer_fixture2`). There are 10 mutants, each with one `killB_` theorem. A missing
or extra registered name is a reported deviation. Helper lemmas and post-hoc theorems are listed
apart in `Axioms.lean` and not counted.

## 10. Files and checks

All new; no existing file is edited.

| file | content |
|---|---|
| `bridge/lakefile.toml` | package `evidence-contracts-bridge`, `defaultTargets = ["Bridge"]`, requires `evidence-contracts-compose2` at `../compose2` |
| `bridge/lean-toolchain` | equal to `compose2/`'s (`leanprover/lean4:v4.36.0`) |
| `bridge/lake-manifest.json` | tool-generated |
| `bridge/.gitignore` | `.lake/` |
| `bridge/Bridge.lean` | the root |
| `bridge/Bridge/Records.lean` | §3.1–§3.3: `XRec`, `RPart`, `Lvl`, `gateId`, `piecesB`, `condsOf`, `issueB`, `RecTrue`, `LvlOK`, `gT`, `ggI`; §6's Q1 universals |
| `bridge/Bridge/Grid.lean` | §3.4, §5.1, §5.2: fixtures, `cx_*`, `cellB_*`, `truthB_*`, `transfer_fixture2` |
| `bridge/Bridge/Refute.lean` | §3.5, §3.6, §5.3: `LRef`, `LReq`, `blocksL`, `issueForB`, `admitQB`; Q3 universals and cells |
| `bridge/Bridge/Rivals.lean` | §3.7, §5.5, §7; the mutants and kills of §5.4; vacuity |
| `bridge/Axioms.lean` | `#print axioms` for every theorem, in the sections Registered / Helpers / Post hoc |
| `bridge/check.sh` | below |
| `README-BRIDGE.md` | results, written after the run, at the study root |

`bridge/check.sh`, modelled on `compose2/check.sh` (`root=../../..`), in order:

1. Bans in the Lean files of `bridge/`: `native_decide`, `bv_decide`, a line-leading `axiom`, and
   the keyword for an unfinished proof (assembled at run time, so no file spells it).
2. Everything outside `research/` unchanged against fee578ce.
3. Pins against 1bb40919: every file of `compose2/`, `compose/`, `location/` and `weakest/`; the
   parent's Lean inputs and its `check.sh`, `p1a-check.sh`, `p2/check.sh`, `s2set/check.sh`;
   `PREREG-LOCATION.md`, `PREREG-LOCATION-AMEND.md`, `README-LOCATION.md`, `PREREG-COMPOSE.md`,
   `PREREG-COMPOSE-AMEND.md`, `README-COMPOSE.md`, `PREREG-COMPOSE2.md`, `README-COMPOSE2.md`.
   `PREREG-BRIDGE.md` against the commit that adds it, and an amendment, if any, against its own
   commit, with the registration's original text required to be a prefix of the pinned file if a
   review response is appended to it. `README-BRIDGE.md` records the commits.
4. No untracked file among these inputs, the registration files, or in `bridge/`. A failure is
   recorded, the remaining steps run, and the script exits nonzero.
5. `lake build`, compiling no product module, with the product `.olean` hashes unchanged. A
   rebuild of `compose2/`'s, `compose/`'s, `location/`'s or `weakest/`'s research modules is
   allowed and reported.
6. `check-axioms.py check --count <total>`, axioms within `propext`, `Classical.choice`,
   `Quot.sound`. The 114 registered names, enumerated in the script, are all declared and equal
   `Axioms.lean`'s Registered section; the listed theorems equal the declared ones; 10 names
   start with `killB_`. **Non-equivalence guard:** each `killB_` statement names `issueB` or
   `admitQB` and the mutant it kills, read from the source by the script.
7. Negative control on a temporary file outside the tree: `forged_bridge`, stating that SILENTG's
   L0 composite passes `tierB` (false: §5.2), closed by the assembled keyword. The exact `depends
   on axioms` line with the assembled axiom name is required, and `check-axioms.py` must reject
   it.
8. `../compose2/check.sh`, once, unchanged. It runs `../compose/check.sh` and everything below it.
   Its result is reported, and a failure fails this check.

Heavy jobs run one at a time, under the lock and the thread and arena limits; no Mathlib. A
`maxHeartbeats` option, if needed, is recorded per theorem as a deviation.

## 11. Threats

- **`D = [s]` is a property of the toy.** A part's truth reads its stage's implementation only at
  `σ.at s`, so the dependency set `[s]` holds by the shape of `RecTrue` and `PartTrue`. Whether a
  real stage's behaviour depends on where the other stages ran is what `Separable` names. BRIDGE
  adds no new unobservable assumption, and does not remove that one.
- **Transferred exhaustive pieces** carry a bound under an exhaustive kind (§3.2). `bridge_sound`
  needs only `BoundOn`, so the soundness results do not depend on the name. A reader of an
  `exhaustiveRun` tag in the product would.
- **Identity.** Runs carry along bytes only. LOCATION's carry along `norm` under
  `tool:order-invariant` is not modelled for composites: the gate refuses it, and `MnormAsByte`
  shows what accepting it unconditionally costs. A conditional carry would need a second tag in
  `reading2`, which COMPOSE2 fixed, and is out of scope here.
- **The summary function of the grid is `sumReq`.** The grid's L0 failures depend on it. The
  universal L0 result (`L0_unsound_any_summary2`) does not, but it uses a mirror stage `ggI`,
  because COMPOSE's common stages are both worse at gpu: with them, a summary of constant cpu
  would make every L0 piece a true bound. That is a property of the fixture, stated here before
  the build.
- **Fixture choice.** The grid is small and every fixture was designed before the build, for one
  question each. Predictions for every cell are stated here, so a match tests the arithmetic and
  the universal theorems, not a discovery. The request grid (bounds 1, 3, 4) is a choice; tier 4
  is decided by the proved chains, and its counts are reported.
- **Toy semantics.** As in COMPOSE §11: stages on `Nat`, `dist` truncating at 0; the link to
  lowered code at a real location is [hyp]; nothing is [meas].
- **Lake.** A path dependency on `compose2/` brings four more packages transitively. If that
  fails, direct requires are added and recorded as a deviation.
- **Name clashes.** `pieces` and `admitB` exist in opened namespaces; the `B` suffixes avoid them.
  A rename forced by the elaborator is a deviation, not a change of meaning.

## 12. Author questions

- **Computed or declared condition sets.** Whether a part record in the product carries a
  per-stage execution record from which its condition set is computed (`condsOf`), or keeps a
  declared set. If declared, whether it must be checked against the record (`bridge_eq_compose`'s
  premise).
- **L2 or L3 for composites.** Whether transfers enter composite claims. If they do: who proves
  them, and what a transferred exhaustive value is called. This is LOCATION's open question about
  `maxErrorObserved`, now for a part.
- **Per-stage records on both parts and on the request.** Under L1–L3, a composite with one part's
  record missing is refused (PARTIAL), and so is a request without a per-stage record. Whether
  that cost is accepted.
- **Identity in composites.** Whether a run part may carry along normalised identity under
  `tool:order-invariant`, and how a composite claim would name it.
- **The reading of a part refutation (Q3, tier 3):** `TBlind` (COMPOSE's `Transport` as built) or
  `Known2`. Carried from LOCATION's and COMPOSE's open decisions, now with the refutation's own
  record and the request's.
- **Admission against the claim's conditions.** Whether `issueFor2` gains the check of
  `issueForB`, so that a request at an assignment outside a claim's conditions is never admitted.
  `MadmitNoCond` shows what omitting it costs.

## 13. Out of scope

- Any reinterpretation of LOCATION's, COMPOSE's or COMPOSE2's results (§0).
- The location inside a soundness result of the product. σ still indexes fixture implementations
  only, and no theorem states what a product site computes.
- Plans of more than two stages, and plans whose stages carry run records. Proof parts of one
  location (`PScope.only`) beyond their definition and `proofAll_pieces`. Estimate parts. Sampled
  parts beyond what `issue2` already does with them (no transfer applies to them).
- Conditional carries along normalised identity; semantic identity for runs.
- Numerics (rounding of real formats, ULPs, relative error, NaN, infinities, signed zero),
  selection over composite asks, P2 routes, and any product change.
- Correspondence between a whole generated library and the evidence for its functions: studied
  elsewhere in the project.

## 14. What would be reported

For each hypothesis of §4: proved, refuted or not built, with the theorem names. The filled tables
of §5, the mutant table with its kill results and the property each flips, the decision tables of
§7, the axiom list, the registered count against 114, and the result of `../compose2/check.sh`.
Every claim is labelled, and "structure checked", "compiled" and "executed" are kept apart.

## Review response (registered before any build)

The independent review found one blocking item and five others. All are answered here, before
anything is built.

- **B1: `adm_chain_L1_L2` is false for "any rule".** `KnownCond` reads the claim's condition set,
  so the narrower L1 set can admit a request that the wider L2 set refuses. Counterexample, on
  BOTHGPU:
  - The refutation is at f's point 3, recorded at CGG.
  - The request is at GGG with bound 4.
  - The L1 claim has condition set {GGG}. CGG is outside it, so the refutation does not block and
    the request is admitted.
  - The L2 claim has condition set GG. CGG is inside it, so the request is refused.

  Changes:
  - `adm_chain_L1_L2` is restricted to `TBlind`, `Known1` and `Known2`.
  - A new [eval] theorem, `knownCond_not_monotone`, registers the counterexample above.
  - §5.3 now says its table is stated for the L2 claim. Under the L1 claim, `KnownCond` also fails
    on RNONDEP.
- **S1: B3's falsification condition holds on `cx_summary` itself.** At L0 the computed set equals
  the declared S2G. B3 now reads: at L2 the computed set is S2C ≠ S2G; at L0 the two are equal,
  and the claim over them is false. It is falsified only if either half fails.
- **S2: the decision order is new, not COMPOSE's.** Its tier 3 ("records on both parts") replaces
  COMPOSE's "no vacuous claim", and its tier 4 adds "a proved inclusion first". §7 is to be read
  as the decision order of this study, not as COMPOSE's. Tier 5 still only reports.
- **S3: why `RtrustDecl` fails.** It fails at tier 1 only on the new fixtures where the record and
  the declaration disagree: SILENTG, MISSG and NORMG. This says nothing about COMPOSE's use of
  `Part.cond`, where declarations were true by construction. COMPOSE's results are not
  reinterpreted.
- **N1: transfers apply to exhaustive pieces only.** `piecesB` returns a proof piece before any
  transfer, so proof pieces are never transferred. The §3.2 sentence is corrected to say so.
- **N2: `refute_elsewhere_uninformative` has no flipping input.** ROUTAG violates its premise
  rather than flipping it, so the theorem joins the four universals listed as having no flipping
  input.

**Registered count: 115** (114 plus `knownCond_not_monotone`), with 10 mutants: 26 [proof] and
89 [eval]/[exh]. `knownCond_not_monotone` belongs to the Q3 family. Where §9's table, §10's step 6
or §14 say 114, this section takes precedence, and the build's registered list and check enumerate
115. This section is pinned at the commit that adds it.
