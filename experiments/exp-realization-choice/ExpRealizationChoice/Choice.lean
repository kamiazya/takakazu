import AssumedOps.Claims
import Evidentc.Target.Cost
import ExpRealizationChoice.Inline

/-!
# The realizations of the channel, the request, and the selector

A *realization* (in the sense of issue #81, not of `experiments/realization-relations`) is one
program for the model on one target. A row of the table (`Candidate`) names a target, the
program, the level of its `exp` (the vocabulary of `experiments/target-capabilities`), its bound
on the model domain in units of `u = 2^-24` (or none), and the premises of that bound. The claim
of the bound is derived with evident-std's `deriveFrom`, so its status and the assumptions it
carries are computed from the premises, not written.

A *request* names a target and either a requirement, a bound `n` and a trust level, or a
realization by name. A trust level is the set of assumption ids it grants (`Trust.grants`), not
a status: both Rust rows carry the baseline assumptions of every generated `f32` function, so a
status requirement `proven` refuses both.

`select` chooses, among the admissible rows of the target, the one of least static cost (`cost`,
from the target AST), then of least bound, then the first in the table; when none is admissible
it fails with the diagnostics of every row. There is no default request, no fallback and no
second pass. `selectWith` takes a `Mode`: `real` is `select`, the others are the mutants of the
negative controls.

Theorems (H4 to H9 of the pre-registration, the core part):

* `diagnose_eq_nil_iff`: a row has no diagnostic exactly when it is admissible;
* `diagnose_reasons`: its diagnostics name each failed condition of `admissible`, and only
  failed ones;
* `select_sound` (H4): a choice is in the table, of the target, admissible, and of least cost
  then bound among the admissible rows;
* `select_error_iff` (H5): `select` fails exactly when no row of the target is admissible, with
  the diagnostics of every row, each non-empty;
* `select_provenOnly` (H6): under a well-formed table, a choice under `provenOnly` calls no
  assumed operation, and its manifest lists none;
* `mem_assumedOpsOf` (H7): an operation is listed exactly when the program calls it;
* `select_monotone`, `select_feasible_mono` (H8): tightening the bound never chooses a less
  accurate row; a met request stays met when it is loosened;
* the outcomes of H9 and the controls, by `decide`, in `ExpRealizationChoice.Outcomes`.

This module depends on Lean core, evident-std, evidentc and the core of assumed-ops only.
-/

namespace ExpRealizationChoice

open Evidentc Evidentc.Ir Evidentc.Assumed AssumedOps

abbrev SClaim := EvidentStd.Assurance.Claim
abbrev SStatus := EvidentStd.Assurance.Status

/-! ## Targets, trust levels and rows -/

inductive Target where
  | rust
  | wgsl
  deriving DecidableEq, Repr

def Target.text : Target → String
  | .rust => "rust"
  | .wgsl => "wgsl"

/-- How a row realizes `exp` (`experiments/target-capabilities`, `Level`). -/
inductive Level where
  | native
  | libraryBacked
  | emulated
  deriving DecidableEq, Repr

def Level.text : Level → String
  | .native => "native"
  | .libraryBacked => "library-backed"
  | .emulated => "emulated"

/-- The assumptions that every generated `f32` function of the target already carries. -/
def baseline : Target → List String
  | .rust => ["rust_f32_is_ieee_binary32", "target_semantics_faithful"]
  | .wgsl => ["target_semantics_faithful"]

/-- The id of the claim that assumes the target's contract of an assumed operation
(`rust_exp_within_bound`, `wgsl_exp_within_bound` in assumed-ops). -/
def opContract (t : Target) (op : AssumedOp) : String :=
  t.text ++ "_" ++ op.name ++ "_within_bound"

inductive Trust where
  | provenOnly
  | assumedAllowed
  deriving DecidableEq, Repr

def Trust.text : Trust → String
  | .provenOnly => "proven-only"
  | .assumedAllowed => "assumed-allowed"

def Trust.parse : String → Option Trust
  | "proven-only" => some .provenOnly
  | "assumed-allowed" => some .assumedAllowed
  | _ => none

/-- The assumptions a trust level grants on a target: the baseline, and with `assumedAllowed`
the contract of `exp`. -/
def Trust.grants : Trust → Target → List String
  | .provenOnly, t => baseline t
  | .assumedAllowed, t => baseline t ++ [opContract t expOp]

/-- `provenOnly` grants less than `assumedAllowed`. -/
def Trust.le : Trust → Trust → Bool
  | .provenOnly, _ => true
  | .assumedAllowed, .assumedAllowed => true
  | .assumedAllowed, .provenOnly => false

theorem Trust.grants_mono {a b : Trust} (h : a.le b = true) (t : Target) {x : String}
    (hx : x ∈ a.grants t) : x ∈ b.grants t := by
  cases a <;> cases b <;> simp_all [Trust.le, Trust.grants]

/-- A row of the table: one realization of the channel on one target. -/
structure Candidate where
  target : Target
  name : String
  program : AProgram
  level : Level
  /-- The bound on the model domain, in units of `u`, or none. -/
  bound : Option Nat
  /-- The ids of the claims the bound is derived from. -/
  premises : List String
  deriving DecidableEq, Repr

def Candidate.claimId (c : Candidate) : String :=
  "channel_error_bound_" ++ c.target.text ++ "_" ++ c.name

def Candidate.scope (c : Candidate) : String :=
  match c.bound with
  | some n => s!"the {c.target.text} function beer_lambert of the {c.name} realization returns, for finite paper, wash in [2^-8, 1] and finite v, k ≥ 0 with v·k ≤ 16, a finite result within {n}·u relative of paper·wash·e^(−v·k), u = 2^-24; outside that domain nothing is claimed"
  | none => s!"no bound of the {c.target.text} function of the {c.name} realization is derived"

/-- The claim of the row's bound, derived from its premises (`none` if one is missing). -/
def Candidate.derived (cs : List SClaim) (c : Candidate) : Option SClaim :=
  EvidentStd.Assurance.deriveFrom cs c.claimId
    ("derived (EvidentStd.Assurance.deriveFrom) from " ++ ", ".intercalate c.premises) c.scope
    c.premises

/-! ## The assumed operations a program calls -/

def callOps : List Decl → List AssumedOp
  | [] => []
  | .call _ op _ :: ds => op :: callOps ds
  | .core _ _ :: ds => callOps ds

def dedup : List AssumedOp → List AssumedOp
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup {x : AssumedOp} : ∀ {l : List AssumedOp}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
    simp only [dedup]
    split
    · next h => rw [mem_dedup]; simp only [List.mem_cons]; constructor
                · exact .inr
                · rintro (rfl | h'); · exact mem_dedup.1 h
                  · exact h'
    · simp [List.mem_cons, mem_dedup]

/-- The assumed operations that the program calls, each once. The manifest's
`assumed_operations` is computed from it. -/
def assumedOpsOf (p : AProgram) : List AssumedOp := dedup (callOps p.decls)

theorem mem_callOps {op : AssumedOp} : ∀ {ds : List Decl},
    op ∈ callOps ds ↔ ∃ n args, Decl.call n op args ∈ ds
  | [] => by simp [callOps]
  | .call n o a :: ds => by
    simp only [callOps, List.mem_cons, mem_callOps]
    constructor
    · rintro (rfl | ⟨n', a', h⟩)
      · exact ⟨n, a, .inl rfl⟩
      · exact ⟨n', a', .inr h⟩
    · rintro ⟨n', a', h | h⟩
      · cases h; exact .inl rfl
      · exact .inr ⟨n', a', h⟩
  | .core n e :: ds => by
    simp only [callOps, List.mem_cons, mem_callOps]
    constructor
    · rintro ⟨n', a', h⟩; exact ⟨n', a', .inr h⟩
    · rintro ⟨n', a', h | h⟩
      · cases h
      · exact ⟨n', a', h⟩

/-- **H7.** An operation is in `assumedOpsOf p` exactly when `p` has a call of it. -/
theorem mem_assumedOpsOf {p : AProgram} {op : AssumedOp} :
    op ∈ assumedOpsOf p ↔ ∃ n args, Decl.call n op args ∈ p.decls := by
  rw [assumedOpsOf, mem_dedup, mem_callOps]

/-- A manifest's list of assumed operations is exact for every program. -/
def ManifestExact (f : AProgram → List AssumedOp) : Prop :=
  ∀ p op, op ∈ f p ↔ ∃ n args, Decl.call n op args ∈ p.decls

theorem manifestExact_assumedOpsOf : ManifestExact assumedOpsOf := fun _ _ => mem_assumedOpsOf

/-! ## Static cost -/

/-- The operations of a Rust function, by the kinds of `Evidentc.Cost`, and a call of an
assumed operation as `f32.<name>`. -/
def rustOps (f : Evidentc.Assumed.Rust.FnDef) : List String :=
  (f.lets.flatMap fun
    | .core _ e => (Cost.rustExpr true e).map Cost.Op.key
    | .call _ op _ => ["f32." ++ op.name]) ++ (Cost.rustExpr true f.result).map Cost.Op.key

def wgslOps (f : Evidentc.Assumed.Wgsl.FnDef) : List String :=
  (f.lets.flatMap fun
    | .core _ e => (Cost.wgslExpr true e).map Cost.Op.key
    | .call _ op _ => ["f32." ++ op.name]) ++ (Cost.wgslExpr true f.result).map Cost.Op.key

/-- The operations of the row's target AST (its `u32` statements, none here, are not counted). -/
def Candidate.ops (c : Candidate) : List String :=
  match c.target with
  | .rust => rustOps (c.program.toRust "beer_lambert")
  | .wgsl => wgslOps (c.program.toWgsl "beer_lambert")

/-- The static cost: the number of operations of the row's target AST. -/
def Candidate.cost (c : Candidate) : Nat := c.ops.length

/-! ## Admissibility and diagnostics -/

inductive Diagnostic where
  /-- The row has no bound on the target. -/
  | noBound
  /-- The row's bound is looser than the request's. -/
  | boundTooLoose (required available : Nat)
  /-- Premises of the row's claim are missing from the claims. -/
  | missingPremises (ids : List String)
  /-- The row's claim is refuted or unknown; the premises that are. -/
  | weakStatus (status : SStatus) (premises : List String)
  /-- The row's claim carries an assumption the request does not grant. -/
  | assumptionNotGranted (id : String)
  /-- No row of the target has the requested name. -/
  | notInTable (name : String)
  deriving DecidableEq, Repr

def Diagnostic.text : Diagnostic → String
  | .noBound => "no bound on this target"
  | .boundTooLoose r a => s!"bound too loose: required {r}u, available {a}u"
  | .missingPremises ids => s!"missing premises {ids}"
  | .weakStatus s ps => s!"claim {Evidentc.Status.text s}, premises {ps}"
  | .assumptionNotGranted a => s!"assumption not granted: {a}"
  | .notInTable n => s!"no realization named {n}"

def Candidate.boundOk (n : Nat) (c : Candidate) : Bool :=
  match c.bound with
  | some m => decide (m ≤ n)
  | none => false

def statusOk (s : SStatus) : Bool := s != .refuted && s != .unknown

def Candidate.statusOk (cs : List SClaim) (c : Candidate) : Bool :=
  match c.derived cs with
  | some d => ExpRealizationChoice.statusOk d.status
  | none => false

def Candidate.granted (cs : List SClaim) (tr : Trust) (c : Candidate) : Bool :=
  match c.derived cs with
  | some d => d.assumptions.all fun a => a ∈ tr.grants c.target
  | none => false

/-- A row meets a requirement: its bound is at most `n`, its claim is neither refuted nor
unknown, and every assumption it carries is granted. -/
def Candidate.admissible (cs : List SClaim) (n : Nat) (tr : Trust) (c : Candidate) : Bool :=
  c.boundOk n && c.statusOk cs && c.granted cs tr

/-- Every reason a row does not meet a requirement. -/
def Candidate.diagnose (cs : List SClaim) (n : Nat) (tr : Trust) (c : Candidate) :
    List Diagnostic :=
  (match c.bound with
    | none => [.noBound]
    | some m => if m ≤ n then [] else [.boundTooLoose n m]) ++
  (match c.derived cs with
    | none => [.missingPremises (c.premises.filter fun i => (cs.find? (·.id == i)).isNone)]
    | some d =>
      (if ExpRealizationChoice.statusOk d.status then [] else
        [.weakStatus d.status (c.premises.filter fun i =>
          match cs.find? (·.id == i) with
          | some p => !ExpRealizationChoice.statusOk p.status
          | none => true)]) ++
      ((d.assumptions.filter fun a => a ∉ tr.grants c.target).map .assumptionNotGranted))

/-- A row has no diagnostic exactly when it is admissible. -/
theorem diagnose_eq_nil_iff (cs : List SClaim) (n : Nat) (tr : Trust) (c : Candidate) :
    c.diagnose cs n tr = [] ↔ c.admissible cs n tr = true := by
  simp only [Candidate.diagnose, Candidate.admissible, Candidate.boundOk, Candidate.statusOk,
    Candidate.granted, List.append_eq_nil_iff, Bool.and_eq_true]
  cases c.bound with
  | none => simp
  | some m =>
    cases c.derived cs with
    | none => simp
    | some d =>
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.all_eq_true, decide_eq_true_eq]
      by_cases hm : m ≤ n <;> by_cases hs : ExpRealizationChoice.statusOk d.status = true <;>
        simp [hm, hs]

/-- A diagnostic of the bound condition (`boundOk`). -/
def Diagnostic.isBound : Diagnostic → Bool
  | .noBound | .boundTooLoose .. => true
  | _ => false

/-- A diagnostic of the status condition (`statusOk`). -/
def Diagnostic.isStatus : Diagnostic → Bool
  | .missingPremises _ | .weakStatus .. => true
  | _ => false

/-- The diagnostics of a row name each failed condition of `admissible`, and only failed ones:
one of the bound exactly when `boundOk` fails, one of the status exactly when `statusOk` fails,
`assumptionNotGranted a` exactly when the derived claim carries `a` and the trust level does not
grant it, and no other kind. -/
theorem diagnose_reasons (cs : List SClaim) (n : Nat) (tr : Trust) (c : Candidate) :
    ((∃ d ∈ c.diagnose cs n tr, d.isBound = true) ↔ c.boundOk n = false) ∧
    ((∃ d ∈ c.diagnose cs n tr, d.isStatus = true) ↔ c.statusOk cs = false) ∧
    (∀ a, Diagnostic.assumptionNotGranted a ∈ c.diagnose cs n tr ↔
      ∃ d, c.derived cs = some d ∧ a ∈ d.assumptions ∧ a ∉ tr.grants c.target) ∧
    (∀ d ∈ c.diagnose cs n tr,
      d.isBound = true ∨ d.isStatus = true ∨ ∃ a, d = .assumptionNotGranted a) := by
  simp only [Candidate.diagnose, Candidate.boundOk, Candidate.statusOk]
  rcases c.bound with _ | m <;> rcases c.derived cs with _ | d
  all_goals
    (try by_cases hm : m ≤ n) <;>
    (try by_cases hs : ExpRealizationChoice.statusOk d.status = true) <;>
    simp_all [Diagnostic.isBound, Diagnostic.isStatus] <;>
    and_intros <;> (intro _ _ _ _ h; subst h; simp [Diagnostic.isBound, Diagnostic.isStatus])

/-! ## Requests and the selector -/

inductive Ask where
  | requirement (bound : Nat) (trust : Trust)
  | byName (name : String)
  deriving DecidableEq, Repr

structure Request where
  target : Target
  ask : Ask
  deriving DecidableEq, Repr

def Request.text (r : Request) : String :=
  match r.ask with
  | .requirement n tr => s!"{r.target.text}, bound {n}u, {tr.text}"
  | .byName nm => s!"{r.target.text}, by name {nm}"

/-- What the selector returns: the row, the request, how it was chosen and the diagnostics of
the rows not chosen (an admissible row not chosen has none: it costs more). -/
structure Choice where
  cand : Candidate
  request : Request
  chosenBy : String
  others : List (String × List Diagnostic)
  deriving Repr

abbrev Refusal := List (String × List Diagnostic)

/-- `c` is at least as good as `b`: less cost, or the same cost and a bound at most `b`'s. -/
def better (c b : Candidate) : Bool :=
  decide (c.cost < b.cost ∨ (c.cost = b.cost ∧ c.bound.getD 0 ≤ b.bound.getD 0))

/-- The best row of a list; on a tie, the first. -/
def pick : List Candidate → Option Candidate
  | [] => none
  | c :: cs =>
    match pick cs with
    | none => some c
    | some b => if better c b then some c else some b

/-- The rows to choose from and how. The mutants of the negative controls:
* `ignoreTrust`: admissibility without the trust condition;
* `ignoreBound`: admissibility without the bound condition;
* `fallback`: when nothing is admissible, the best row with a bound instead of a refusal;
* `requestOrder`: below `n = 30` the costliest admissible row, from `30` up the cheapest. -/
inductive Mode where
  | real
  | ignoreTrust
  | ignoreBound
  | fallback
  | requestOrder
  deriving DecidableEq, Repr

def Mode.admissible (cs : List SClaim) (n : Nat) (tr : Trust) (c : Candidate) : Mode → Bool
  | .ignoreTrust => c.boundOk n && c.statusOk cs
  | .ignoreBound => c.bound.isSome && c.statusOk cs && c.granted cs tr
  | _ => c.admissible cs n tr

/-- The costliest row of a list (a mutant's choice). -/
def pickWorst : List Candidate → Option Candidate
  | [] => none
  | c :: cs =>
    match pickWorst cs with
    | none => some c
    | some b => if b.cost ≤ c.cost then some c else some b

def selectWith (m : Mode) (tbl : List Candidate) (cs : List SClaim) (r : Request) :
    Except Refusal Choice :=
  let cands := tbl.filter (·.target == r.target)
  match r.ask with
  | .requirement n tr =>
    let adm := cands.filter (m.admissible cs n tr)
    let chosen := match m with
      | .requestOrder => if n < 30 then pickWorst adm else pick adm
      | .fallback => (pick adm).orElse fun _ => pick (cands.filter (·.bound.isSome))
      | _ => pick adm
    match chosen with
    | some c => .ok ⟨c, r, "requirement",
        (cands.filter (·.name != c.name)).map fun d => (d.name, d.diagnose cs n tr)⟩
    | none => .error (cands.map fun c => (c.name, c.diagnose cs n tr))
  | .byName nm =>
    match cands.find? (·.name == nm) with
    | some c => .ok ⟨c, r, "name", []⟩
    | none => .error [(nm, [.notInTable nm])]

/-- The selector. -/
def select : List Candidate → List SClaim → Request → Except Refusal Choice := selectWith .real

/-! ## Properties of a selector -/

section Properties

variable (tbl : List Candidate) (cs : List SClaim)

/-- A choice for a requirement is a row of the table, of the target, and admissible. -/
def Sound (sel : Request → Except Refusal Choice) : Prop :=
  ∀ t n tr ch, sel ⟨t, .requirement n tr⟩ = .ok ch →
    ch.cand ∈ tbl ∧ ch.cand.target = t ∧ ch.cand.admissible cs n tr = true

/-- When no row of the target is admissible, the selector refuses. -/
def NoDowngrade (sel : Request → Except Refusal Choice) : Prop :=
  ∀ t n tr, (∀ c ∈ tbl, c.target = t → c.admissible cs n tr = false) →
    ∃ ds, sel ⟨t, .requirement n tr⟩ = .error ds

/-- A choice under `provenOnly` calls no assumed operation. -/
def ProvenOnlySafe (sel : Request → Except Refusal Choice) : Prop :=
  ∀ t n ch, sel ⟨t, .requirement n .provenOnly⟩ = .ok ch → assumedOpsOf ch.cand.program = []

/-- Tightening the bound never chooses a row with a larger bound. -/
def Monotone (sel : Request → Except Refusal Choice) : Prop :=
  ∀ t tr n n' x y, n' ≤ n → sel ⟨t, .requirement n' tr⟩ = .ok y →
    sel ⟨t, .requirement n tr⟩ = .ok x → y.cand.bound.getD 0 ≤ x.cand.bound.getD 0

/-- A row that calls an assumed operation carries the target's contract of it. -/
def WellFormed : Prop :=
  ∀ c ∈ tbl, ∀ d, c.derived cs = some d → ∀ op ∈ assumedOpsOf c.program,
    opContract c.target op ∈ d.assumptions

end Properties

/-! ## Lemmas about `better` and `pick` -/

theorem better_refl (c : Candidate) : better c c = true := by simp [better]

theorem better_trans {a b c : Candidate} (h1 : better a b = true) (h2 : better b c = true) :
    better a c = true := by
  simp only [better, decide_eq_true_eq] at *; omega

theorem better_total {a b : Candidate} (h : better a b = false) : better b a = true := by
  simp only [better, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega

theorem pick_mem : ∀ {l : List Candidate} {x : Candidate}, pick l = some x → x ∈ l
  | [], _, h => by cases h
  | c :: cs, x, h => by
    simp only [pick] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · next b hb =>
      split at h
      · cases h; exact List.mem_cons_self ..
      · cases h; exact List.mem_cons_of_mem _ (pick_mem hb)

theorem pick_eq_none : ∀ {l : List Candidate}, pick l = none ↔ l = []
  | [] => by simp [pick]
  | c :: cs => by
    simp only [pick, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> simp

theorem pick_best : ∀ {l : List Candidate} {x : Candidate}, pick l = some x →
    ∀ d ∈ l, better x d = true
  | [], _, h => by cases h
  | c :: cs, x, h => by
    simp only [pick] at h
    split at h
    · next hn =>
      cases h
      intro d hd
      cases hd with
      | head => exact better_refl _
      | tail _ hd =>
        rw [pick_eq_none.1 hn] at hd
        cases hd
    · next b hb =>
      have ih := pick_best hb
      split at h
      · next hcb =>
        cases h
        intro d hd
        cases hd with
        | head => exact better_refl _
        | tail _ hd => exact better_trans hcb (ih d hd)
      · next hcb =>
        cases h
        intro d hd
        cases hd with
        | head => exact better_total (by simpa using hcb)
        | tail _ hd => exact ih d hd

/-! ## H4, H5: soundness and refusal -/

section Select

variable {tbl : List Candidate} {cs : List SClaim}

theorem select_requirement (t : Target) (n : Nat) (tr : Trust) :
    select tbl cs ⟨t, .requirement n tr⟩ =
      match pick ((tbl.filter (·.target == t)).filter (·.admissible cs n tr)) with
      | some c => .ok ⟨c, ⟨t, .requirement n tr⟩, "requirement",
          ((tbl.filter (·.target == t)).filter (·.name != c.name)).map
            fun d => (d.name, d.diagnose cs n tr)⟩
      | none => .error ((tbl.filter (·.target == t)).map fun c => (c.name, c.diagnose cs n tr)) :=
  rfl

/-- **H4, the core part.** A choice is a row of the table, of the target, admissible, and at
least as good (`better`) as every admissible row of the target. -/
theorem select_sound {t : Target} {n : Nat} {tr : Trust} {ch : Choice}
    (h : select tbl cs ⟨t, .requirement n tr⟩ = .ok ch) :
    ch.cand ∈ tbl ∧ ch.cand.target = t ∧ ch.cand.admissible cs n tr = true ∧
      ∀ d ∈ tbl, d.target = t → d.admissible cs n tr = true → better ch.cand d = true := by
  rw [select_requirement] at h
  split at h
  · next c hc =>
    cases h
    have hm := pick_mem hc
    simp only [List.mem_filter, beq_iff_eq] at hm
    refine ⟨hm.1.1, hm.1.2, hm.2, fun d hd ht ha => pick_best hc d ?_⟩
    simp [List.mem_filter, hd, ht, ha]
  · cases h

theorem sound_select : Sound tbl cs (select tbl cs) := fun _ _ _ _ h =>
  let ⟨a, b, c, _⟩ := select_sound h
  ⟨a, b, c⟩

/-- **H5.** `select` refuses a requirement exactly when no row of the target is admissible, and
then with the diagnostics of every row of the target, each of them non-empty. -/
theorem select_error_iff {t : Target} {n : Nat} {tr : Trust} {ds : Refusal} :
    select tbl cs ⟨t, .requirement n tr⟩ = .error ds ↔
      (∀ c ∈ tbl, c.target = t → c.admissible cs n tr = false) ∧
        ds = (tbl.filter (·.target == t)).map fun c => (c.name, c.diagnose cs n tr) := by
  rw [select_requirement]
  split
  · next c hc =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall
    have hm := pick_mem hc
    simp only [List.mem_filter, beq_iff_eq] at hm
    rw [hall c hm.1.1 hm.1.2] at hm
    exact absurd hm.2 (by simp)
  · next hc =>
    rw [pick_eq_none, List.filter_eq_nil_iff] at hc
    simp only [Except.error.injEq]
    constructor
    · intro h
      refine ⟨fun c hc' ht => ?_, h.symm⟩
      have := hc c (by simp [List.mem_filter, hc', ht])
      simpa using this
    · exact fun h => h.2.symm

theorem select_error_nonempty {t : Target} {n : Nat} {tr : Trust} {ds : Refusal}
    (h : select tbl cs ⟨t, .requirement n tr⟩ = .error ds) : ∀ e ∈ ds, e.2 ≠ [] := by
  obtain ⟨hall, rfl⟩ := select_error_iff.1 h
  intro e he
  simp only [List.mem_map, List.mem_filter, beq_iff_eq] at he
  obtain ⟨c, ⟨hc, ht⟩, rfl⟩ := he
  intro hd
  rw [diagnose_eq_nil_iff, hall c hc ht] at hd
  cases hd

theorem noDowngrade_select : NoDowngrade tbl cs (select tbl cs) := by
  intro t n tr hall
  cases h : select tbl cs ⟨t, .requirement n tr⟩ with
  | error ds => exact ⟨ds, rfl⟩
  | ok ch =>
    obtain ⟨hm, ht, ha, -⟩ := select_sound h
    rw [hall _ hm ht] at ha
    cases ha

/-! ## H6: proven only -/

theorem opContract_not_baseline (t : Target) (op : AssumedOp) (h : op = expOp) :
    opContract t op ∉ baseline t := by
  subst h; cases t <;> decide

/-- **H6.** In a well-formed table whose rows call `exp` only, a choice under `provenOnly`
calls no assumed operation, so its manifest's `assumed_operations` is empty. -/
theorem provenOnlySafe_select (hwf : WellFormed tbl cs)
    (hexp : ∀ c ∈ tbl, ∀ op ∈ assumedOpsOf c.program, op = expOp) :
    ProvenOnlySafe (select tbl cs) := by
  intro t n ch h
  obtain ⟨hm, ht, ha, -⟩ := select_sound h
  simp only [Candidate.admissible, Candidate.granted, Bool.and_eq_true] at ha
  obtain ⟨⟨-, -⟩, hg⟩ := ha
  cases hd : ch.cand.derived cs with
  | none => rw [hd] at hg; cases hg
  | some d =>
    rw [hd, List.all_eq_true] at hg
    cases hops : assumedOpsOf ch.cand.program with
    | nil => rfl
    | cons op rest =>
      have hop : op ∈ assumedOpsOf ch.cand.program := by rw [hops]; exact List.mem_cons_self ..
      have hc := hwf _ hm d hd op hop
      have := hg _ hc
      simp only [Trust.grants] at this
      exact absurd (of_decide_eq_true this) (opContract_not_baseline _ _ (hexp _ hm op hop))

/-! ## H8: monotonicity -/

theorem admissible_bound {n : Nat} {tr : Trust} {c : Candidate}
    (h : c.admissible cs n tr = true) : ∃ m, c.bound = some m ∧ m ≤ n := by
  simp only [Candidate.admissible, Candidate.boundOk, Bool.and_eq_true] at h
  obtain ⟨⟨hb, -⟩, -⟩ := h
  cases hc : c.bound with
  | none => rw [hc] at hb; cases hb
  | some m => rw [hc] at hb; exact ⟨m, rfl, by simpa using hb⟩

theorem admissible_mono {n n' : Nat} {tr tr' : Trust} {c : Candidate} (hn : n' ≤ n)
    (htr : tr'.le tr = true) (h : c.admissible cs n' tr' = true) :
    c.admissible cs n tr = true := by
  simp only [Candidate.admissible, Candidate.boundOk, Candidate.granted, Bool.and_eq_true]
    at h ⊢
  obtain ⟨⟨hb, hs⟩, hg⟩ := h
  refine ⟨⟨?_, hs⟩, ?_⟩
  · cases hc : c.bound with
    | none => rw [hc] at hb; cases hb
    | some m => rw [hc] at hb; simp at hb ⊢; omega
  · cases hd : c.derived cs with
    | none => rw [hd] at hg; cases hg
    | some d =>
      simp only [hd, List.all_eq_true] at hg ⊢
      intro a ha
      have := hg a ha
      simp only [decide_eq_true_eq] at this ⊢
      exact Trust.grants_mono htr _ this

/-- An admissible row under `n` that is not admissible under `n' ≤ n` (same trust) has a bound
above `n'`. -/
theorem admissible_drop {n n' : Nat} {tr : Trust} {c : Candidate}
    (h : c.admissible cs n tr = true) (h' : c.admissible cs n' tr = false) :
    n' < c.bound.getD 0 := by
  simp only [Candidate.admissible, Candidate.boundOk, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hs⟩, hg⟩ := h
  simp only [Candidate.admissible, Candidate.boundOk, hs, hg, Bool.and_true] at h'
  cases hc : c.bound with
  | none => rw [hc] at hb; cases hb
  | some m => rw [hc] at h'; simp at h' ⊢; omega

/-- **H8, accuracy.** For a fixed target and trust level, tightening the bound never chooses a
row with a larger bound. -/
theorem select_monotone : Monotone (select tbl cs) := by
  intro t tr n n' x y hn hy hx
  obtain ⟨hym, hyt, hya, -⟩ := select_sound hy
  obtain ⟨hxm, hxt, hxa, hxb⟩ := select_sound hx
  obtain ⟨my, hmy, hmy'⟩ := admissible_bound hya
  cases hx' : x.cand.admissible cs n' tr with
  | false =>
    have := admissible_drop hxa hx'
    rw [hmy]; simp only [Option.getD_some]; omega
  | true =>
    obtain ⟨-, -, -, hyb⟩ := select_sound hy
    have h1 := hyb _ hxm hxt hx'
    have h2 := hxb _ hym hyt (admissible_mono hn (by cases tr <;> rfl) hya)
    simp only [better, decide_eq_true_eq] at h1 h2
    omega

/-- **H8, feasibility.** A met requirement stays met when its bound is loosened or its trust
level grants more. -/
theorem select_feasible_mono {t : Target} {n n' : Nat} {tr tr' : Trust} {y : Choice}
    (hn : n' ≤ n) (htr : tr'.le tr = true) (hy : select tbl cs ⟨t, .requirement n' tr'⟩ = .ok y) :
    ∃ x, select tbl cs ⟨t, .requirement n tr⟩ = .ok x := by
  obtain ⟨hym, hyt, hya, -⟩ := select_sound hy
  cases h : select tbl cs ⟨t, .requirement n tr⟩ with
  | ok x => exact ⟨x, rfl⟩
  | error ds =>
    obtain ⟨hall, -⟩ := select_error_iff.1 h
    have := hall _ hym hyt
    rw [admissible_mono hn htr hya] at this
    cases this

end Select

end ExpRealizationChoice
