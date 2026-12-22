import Location.Stage
import EvidenceContracts.ValuedS2

/-!
# The subject of evidence: byte, normalised and semantic identity of emitted text (Q2)

Pre-registration: `PREREG-LOCATION.md` §3.3, §4 (H2), §5.2, §6, as amended by
`PREREG-LOCATION-AMEND.md` §3, §4 and §12, and its re-review response (N-a).

An emitted text is a list of lines (`Text := List String`, amendment §12), one function per line,
`name=stmt;stmt;…`, with the statements `inc`, `dbl`, `half` and `call:f` on an accumulator and
`main` the entry. `meaning` parses the text and evaluates it with a call-depth fuel of
`t.length + 1`; it fails on a line that does not parse, an unknown statement, a repeated name, a
missing `main`, and when the evaluation at 0 exhausts the fuel. That the last happens exactly when
the call graph from `main` is cyclic is stated by the amendment and not proved here.

`execT` is the toolchain's executed function, an opaque fixture apart from `meaning`. Proof
records are about `meaning`; run records are about an executed function `ex`. Two named
assumptions relate the two: `OrderInv` (`tool:order-invariant`) and `Faithful`
(`tool:faithful`). Neither is established; `execT` violates both.
-/

namespace EvidenceContracts.Location

open EvidenceContracts
open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

/-! ## The text model -/

abbrev Text := List String

inductive Stmt where
  | inc
  | dbl
  | half
  | call (f : List Char)
  deriving DecidableEq, Repr

def parseStmt : List Char → Option Stmt
  | ['i', 'n', 'c'] => some .inc
  | ['d', 'b', 'l'] => some .dbl
  | ['h', 'a', 'l', 'f'] => some .half
  | 'c' :: 'a' :: 'l' :: 'l' :: ':' :: f => some (.call f)
  | _ => none

/-- The part before the first `c`, and the rest after it if there is one. -/
def splitFirst (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs =>
    if x = c then ([], some xs) else
      match splitFirst c xs with
      | (a, b) => (x :: a, b)

/-- The parts between the occurrences of `c`. -/
def splitAll (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    if x = c then [] :: splitAll c xs else
      match splitAll c xs with
      | [] => [[x]]
      | w :: ws => (x :: w) :: ws

/-- A line: its name and its statements. -/
def parseLine (l : String) : Option (List Char × List Stmt) :=
  match splitFirst '=' l.toList with
  | (name, some body) => ((splitAll ';' body).mapM parseStmt).map fun ss => (name, ss)
  | (_, none) => none

abbrev Defs := List (List Char × List Stmt)

/-- The body of the first function named `f`. -/
def look : Defs → List Char → Option (List Stmt)
  | [], _ => none
  | (n, b) :: ds, f => if n = f then some b else look ds f

def runWith (ev : List Char → Nat → Option Nat) : List Stmt → Nat → Option Nat
  | [], x => some x
  | .inc :: ss, x => runWith ev ss (x + 1)
  | .dbl :: ss, x => runWith ev ss (2 * x)
  | .half :: ss, x => runWith ev ss (x / 2)
  | .call g :: ss, x =>
    match ev g x with
    | none => none
    | some y => runWith ev ss y

/-- Evaluation with call-depth fuel. -/
def evalF : Nat → Defs → List Char → Nat → Option Nat
  | 0, _, _, _ => none
  | n + 1, ds, f, x =>
    match look ds f with
    | none => none
    | some b => runWith (evalF n ds) b x

def parseAll (t : Text) : Option Defs :=
  if t.all fun l => (parseLine l).isSome then some (t.filterMap parseLine) else none

def mainName : List Char := ['m', 'a', 'i', 'n']

/-- The meaning, with the duplicate-name check switched by `dupCheck` (its mutant is
`MdupFirst`). -/
def meaningG (dupCheck : Bool) (t : Text) : Option (Nat → Nat) :=
  match parseAll t with
  | none => none
  | some ds =>
    if (!dupCheck || decide (ds.map Prod.fst).Nodup) && (look ds mainName).isSome &&
        (evalF (t.length + 1) ds mainName 0).isSome then
      some fun x => (evalF (t.length + 1) ds mainName x).getD 0
    else none

/-- **The meaning** of a text. -/
def meaning (t : Text) : Option (Nat → Nat) := meaningG true t

/-- `MdupFirst`: the first of duplicate names wins. -/
def meaningDF (t : Text) : Option (Nat → Nat) := meaningG false t

/-- The normalisation: the lines (top-level functions) sorted. -/
def normS (t : Text) : Text := t.mergeSort fun a b => decide (a ≤ b)

def byteEq (t t' : Text) : Prop := t = t'
def normEq (t t' : Text) : Prop := normS t = normS t'
def semEq (t t' : Text) : Prop :=
  ∃ f f', meaning t = some f ∧ meaning t' = some f' ∧ ∀ x ∈ R, f x = f' x

/-- The decidable form of `semEq`, for the fixtures. -/
def semEqB (t t' : Text) : Bool :=
  match meaning t, meaning t' with
  | some f, some f' => R.all fun x => f x == f' x
  | _, _ => false

theorem semEq_iff (t t' : Text) : semEq t t' ↔ semEqB t t' = true := by
  unfold semEq semEqB
  cases meaning t <;> cases meaning t' <;> simp

/-- A per-function digest: the line of `name`. -/
def digest (t : Text) (name : String) : Option String :=
  t.find? fun l => (splitFirst '=' l.toList).1 == name.toList

/-- The bytes of a text. -/
def print (t : Text) : String := "\n".intercalate t

/-! ## Helpers: the link to bytes, and the call depth -/

theorem map_toList_inj : ∀ {t t' : Text}, t.map String.toList = t'.map String.toList → t = t'
  | [], [], _ => rfl
  | a :: t, b :: t', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [String.toList_injective h.1, map_toList_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- With no empty text and no newline in a line, two texts print to the same bytes exactly when
they are the same list of lines (re-review N-a). -/
theorem print_inj {t t' : Text} (ht : t ≠ []) (ht' : t' ≠ [])
    (hl : ∀ l ∈ t, '\n' ∉ l.toList) (hl' : ∀ l ∈ t', '\n' ∉ l.toList) :
    print t = print t' ↔ t = t' := by
  constructor
  · intro h
    have h1 := congrArg String.toList h
    simp only [print, String.toList_intercalate] at h1
    have hs : ∀ (u : Text), u ≠ [] → (∀ l ∈ u, '\n' ∉ l.toList) →
        (List.intercalate "\n".toList (u.map String.toList)).splitOn '\n' = u.map String.toList := by
      intro u hu hlu
      exact List.splitOn_intercalate '\n' (by simpa using hlu) (by simpa using hu)
    have h2 := hs t ht hl
    rw [h1, hs t' ht' hl'] at h2
    exact map_toList_inj h2.symm
  · intro h; rw [h]

theorem runWith_isSome {ev : List Char → Nat → Option Nat}
    (hev : ∀ g x y, (ev g x).isSome = (ev g y).isSome) :
    ∀ (ss : List Stmt) (x y : Nat), (runWith ev ss x).isSome = (runWith ev ss y).isSome
  | [], _, _ => rfl
  | .inc :: ss, x, y => runWith_isSome hev ss _ _
  | .dbl :: ss, x, y => runWith_isSome hev ss _ _
  | .half :: ss, x, y => runWith_isSome hev ss _ _
  | .call g :: ss, x, y => by
    simp only [runWith]
    have h := hev g x y
    cases hx : ev g x <;> cases hy : ev g y <;> rw [hx, hy] at h <;> simp at h ⊢
    exact runWith_isSome hev ss _ _

/-- The call depth does not depend on the input: `eval x` fails exactly when `eval 0` fails, so the
default of `getD` in `meaning` is never read (amendment §12). -/
theorem evalF_isSome (ds : Defs) : ∀ (n : Nat) (f : List Char) (x y : Nat),
    (evalF n ds f x).isSome = (evalF n ds f y).isSome
  | 0, _, _, _ => rfl
  | n + 1, f, x, y => by
    simp only [evalF]
    cases look ds f with
    | none => rfl
    | some b => exact runWith_isSome (evalF_isSome ds n) b x y

/-! ## Permutation invariance of `meaning` -/

theorem look_some_iff : ∀ {ds : Defs} {f : List Char} {b : List Stmt}, (ds.map Prod.fst).Nodup →
    (look ds f = some b ↔ (f, b) ∈ ds)
  | [], _, _, _ => by simp [look]
  | (n, b') :: ds, f, b, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons, Prod.mk.injEq]
    by_cases hn : n = f
    · subst hn
      have hl : look ((n, b') :: ds) n = some b' := by simp [look]
      rw [hl, Option.some.injEq]
      constructor
      · rintro rfl; exact .inl ⟨rfl, rfl⟩
      · rintro (⟨-, h⟩ | h)
        · exact h.symm
        · exact absurd (List.mem_map.2 ⟨_, h, rfl⟩) hnd.1
    · have hl : look ((n, b') :: ds) f = look ds f := by simp [look, hn]
      rw [hl, look_some_iff hnd.2]
      constructor
      · exact .inr
      · rintro (h | h)
        · exact absurd h.1.symm hn
        · exact h

theorem look_perm {ds ds' : Defs} (hnd : (ds.map Prod.fst).Nodup) (hp : ds.Perm ds') (f : List Char) :
    look ds f = look ds' f := by
  have hnd' : (ds'.map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).1 hnd
  apply Option.ext
  intro b
  rw [look_some_iff hnd, look_some_iff hnd']
  exact hp.mem_iff

theorem evalF_congr {ds ds' : Defs} (h : ∀ f, look ds f = look ds' f) :
    ∀ n, evalF n ds = evalF n ds'
  | 0 => rfl
  | n + 1 => by
    funext f x
    simp only [evalF, h f, evalF_congr h n]

theorem parseAll_perm {t t' : Text} (hp : t.Perm t') :
    (parseAll t = none ∧ parseAll t' = none) ∨
      ∃ ds ds', parseAll t = some ds ∧ parseAll t' = some ds' ∧ ds.Perm ds' := by
  have hall : (t.all fun l => (parseLine l).isSome) = (t'.all fun l => (parseLine l).isSome) := by
    cases h1 : t.all (fun l => (parseLine l).isSome) <;>
      cases h2 : t'.all (fun l => (parseLine l).isSome) <;> try rfl
    · rw [List.all_eq_true] at h2
      have : (t.all fun l => (parseLine l).isSome) = true :=
        List.all_eq_true.2 fun l hl => h2 l (hp.mem_iff.1 hl)
      rw [h1] at this; cases this
    · rw [List.all_eq_true] at h1
      have : (t'.all fun l => (parseLine l).isSome) = true :=
        List.all_eq_true.2 fun l hl => h1 l (hp.mem_iff.2 hl)
      rw [h2] at this; cases this
  unfold parseAll
  rw [hall]
  cases t'.all fun l => (parseLine l).isSome
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl, hp.filterMap parseLine⟩

/-- `meaning` does not depend on the order of the lines. -/
theorem meaning_perm {t t' : Text} (hp : t.Perm t') : meaning t = meaning t' := by
  unfold meaning meaningG
  rcases parseAll_perm hp with ⟨h1, h2⟩ | ⟨ds, ds', h1, h2, hpd⟩
  · rw [h1, h2]
  · rw [h1, h2, hp.length_eq]
    simp only [Bool.not_true, Bool.false_or]
    have hnd : (ds.map Prod.fst).Nodup ↔ (ds'.map Prod.fst).Nodup := (hpd.map Prod.fst).nodup_iff
    by_cases hn : (ds.map Prod.fst).Nodup
    · have hn' := hnd.1 hn
      have hl := look_perm hn hpd
      have he := evalF_congr hl (t'.length + 1)
      simp only [hn, hn', decide_true, Bool.true_and, hl, he]
    · have hn' : ¬ (ds'.map Prod.fst).Nodup := fun h => hn (hnd.2 h)
      simp only [hn, hn', decide_false, Bool.false_and, Bool.false_eq_true, if_false]

/-! ## Evidence about texts -/

/-- The target of the Q2 fixtures. -/
def m2 (x : Nat) : Nat := 2 * x + 2

/-- A proof about `t` (including a kernel-exhaustive check over `meaning`): its meaning is within
`acc` of `m2` over `R`. -/
def PrfT (t : Text) (acc : Nat) : Prop := ∃ f, meaning t = some f ∧ maxErrOf f m2 ≤ acc

/-- An exhaustive run of the executed function `ex` on `t`: the value is the largest error. -/
def ExhT (ex : Text → Nat → Nat) (t : Text) (v : Nat) : Prop := v = maxErrOf (ex t) m2

/-- A sampled run: the value is a lower bound on the largest error. -/
def SmpT (ex : Text → Nat → Nat) (t : Text) (v : Nat) : Prop := v ≤ maxErrOf (ex t) m2

/-- `tool:order-invariant`. -/
def OrderInv (ex : Text → Nat → Nat) : Prop := ∀ t t', normEq t t' → ex t = ex t'

/-- `tool:faithful`. -/
def Faithful (ex : Text → Nat → Nat) : Prop := ∀ t f, meaning t = some f → ex t = f

/-! ## The fixtures of §5.2 -/

def tA : Text := ["main=call:h;dbl", "h=inc"]
def tA' : Text := ["h=inc", "main=call:h;dbl"]
def tB : Text := ["main=inc;dbl"]
def tC : Text := ["main=call:h;dbl", "h=dbl"]
def tS1 : Text := ["main=inc;dbl"]
def tS2 : Text := ["main=dbl;inc"]
def tD1 : Text := ["h=inc", "h=dbl", "main=call:h"]
def tD2 : Text := ["h=dbl", "h=inc", "main=call:h"]

/-- The executed function of the fixtures: `meaning`, except at `(A′, 3)` and `(B, 5)`, where it
returns one more. -/
def execT (t : Text) (x : Nat) : Nat :=
  (match meaning t with
    | some f => f x
    | none => 0) + if (t = tA' ∧ x = 3) ∨ (t = tB ∧ x = 5) then 1 else 0

/-! ## Evaluating the normalisation on the fixtures

`List.mergeSort` is defined by well-founded recursion and does not reduce in the kernel, so the
sorted fixtures are computed through core's equations (`mergeSort_append`, `mergeSort_pair`,
`cons_merge_cons`) and `simp`'s `decide`. -/

theorem mergeSort_three {α : Type} (le : α → α → Bool) (a b c : α) :
    [a, b, c].mergeSort le = List.merge ([a, b].mergeSort le) [c] le := by
  have := List.mergeSort_append (le := le) [a, b] [c] (by simp) (by simp)
  simpa using this

syntax "sort_eval" : tactic
macro_rules
  | `(tactic| sort_eval) =>
    `(tactic| simp (config := { decide := true }) only [normS, tA, tA', tB, tC, tS1, tS2, tD1, tD2,
        mergeSort_three, List.mergeSort_pair, List.mergeSort_singleton, List.cons_merge_cons,
        List.merge_right, List.nil_merge, ite_true, ite_false])

theorem normS_A : normS tA = ["h=inc", "main=call:h;dbl"] := by sort_eval
theorem normS_A' : normS tA' = ["h=inc", "main=call:h;dbl"] := by sort_eval
theorem normS_B : normS tB = ["main=inc;dbl"] := by sort_eval
theorem normS_C : normS tC = ["h=dbl", "main=call:h;dbl"] := by sort_eval
theorem normS_S1 : normS tS1 = ["main=inc;dbl"] := by sort_eval
theorem normS_S2 : normS tS2 = ["main=dbl;inc"] := by sort_eval
theorem normS_D1 : normS tD1 = ["h=dbl", "h=inc", "main=call:h"] := by sort_eval
theorem normS_D2 : normS tD2 = ["h=dbl", "h=inc", "main=call:h"] := by sort_eval

/-! ## H2a: byte ⇒ norm ⇒ sem -/

/-- **byte_imp_norm.** -/
theorem byte_imp_norm {t t' : Text} (h : byteEq t t') : normEq t t' := by
  unfold byteEq at h; subst h; rfl

theorem perm_of_normEq {t t' : Text} (h : normEq t t') : t.Perm t' :=
  ((List.mergeSort_perm t _).symm.trans (by unfold normEq normS at h; rw [h])).trans
    (List.mergeSort_perm t' _)

/-- **norm_imp_sem.** Two texts with the same normal form have the same meaning; when it exists,
they are semantically equal. -/
theorem norm_imp_sem {t t' : Text} (h : normEq t t') (hs : (meaning t).isSome = true) :
    semEq t t' := by
  have he := meaning_perm (perm_of_normEq h)
  cases hm : meaning t with
  | none => rw [hm] at hs; cases hs
  | some f => exact ⟨f, f, hm, by rw [← he, hm], fun _ _ => rfl⟩

/-- **strict_byte_norm** [eval]: REORDER (finding 3). -/
theorem strict_byte_norm : normEq tA tA' ∧ ¬ byteEq tA tA' := by
  refine ⟨by unfold normEq; rw [normS_A, normS_A'], ?_⟩
  unfold byteEq tA tA'; decide +kernel

/-- **strict_norm_sem** [eval]: REWRITE. -/
theorem strict_norm_sem : semEq tA tB ∧ ¬ normEq tA tB := by
  refine ⟨(semEq_iff _ _).2 (by decide +kernel), ?_⟩
  unfold normEq; rw [normS_A, normS_B]; decide +kernel

/-! ## H2b–H2c: what carries along which relation -/

/-- **proof_carry_byte.** -/
theorem proof_carry_byte {t t' : Text} {acc : Nat} (h : byteEq t t') (hp : PrfT t acc) :
    PrfT t' acc := by
  unfold byteEq at h; subst h; exact hp

/-- **proof_carry_sem.** -/
theorem proof_carry_sem {t t' : Text} {acc : Nat} (h : semEq t t') (hp : PrfT t acc) :
    PrfT t' acc := by
  obtain ⟨f, f', h1, h2, h3⟩ := h
  obtain ⟨g, hg, hacc⟩ := hp
  rw [h1] at hg
  cases hg
  exact ⟨f', h2, by rw [← maxErrOf_congr h3]; exact hacc⟩

/-- **proof_carry_norm.** -/
theorem proof_carry_norm {t t' : Text} {acc : Nat} (h : normEq t t') (hp : PrfT t acc) :
    PrfT t' acc := by
  obtain ⟨f, hf, hacc⟩ := hp
  exact ⟨f, by rw [← meaning_perm (perm_of_normEq h)]; exact hf, hacc⟩

/-- **run_carry_byte.** Exhaustive and sampled runs carry along byte identity. -/
theorem run_carry_byte (ex : Text → Nat → Nat) {t t' : Text} {v : Nat} (h : byteEq t t') :
    (ExhT ex t v → ExhT ex t' v) ∧ (SmpT ex t v → SmpT ex t' v) := by
  unfold byteEq at h; subst h; exact ⟨id, id⟩

/-- **run_carry_norm.** Runs carry along normalised identity under `tool:order-invariant`. -/
theorem run_carry_norm (ex : Text → Nat → Nat) (hinv : OrderInv ex) {t t' : Text} {v : Nat}
    (h : normEq t t') : (ExhT ex t v → ExhT ex t' v) ∧ (SmpT ex t v → SmpT ex t' v) := by
  unfold ExhT SmpT
  rw [hinv t t' h]
  exact ⟨id, id⟩

/-- **run_carry_sem_faithful.** Runs carry along semantic identity under `tool:faithful`. -/
theorem run_carry_sem_faithful (ex : Text → Nat → Nat) (hf : Faithful ex) {t t' : Text} {v : Nat}
    (h : semEq t t') : (ExhT ex t v → ExhT ex t' v) ∧ (SmpT ex t v → SmpT ex t' v) := by
  obtain ⟨f, f', h1, h2, h3⟩ := h
  have he : maxErrOf (ex t) m2 = maxErrOf (ex t') m2 := by
    rw [hf t f h1, hf t' f' h2]; exact maxErrOf_congr h3
  unfold ExhT SmpT
  rw [he]
  exact ⟨id, id⟩

/-- **carry_both.** A run carried along byte identity and applied across assignments under L2 is
sound: with a plan family `ex2` that, for the run's text, depends only on `D` (proved), an
exhaustive value recorded at `σ` bounds the error at every `σ'` that agrees with `σ` on `D`. -/
theorem carry_both (ex2 : Text → Assign → Nat → Nat) (D : List Stage) {t t' : Text}
    (hD : ∀ σ σ', agree D σ σ' = true → ∀ x ∈ R, ex2 t' σ x = ex2 t' σ' x)
    {σ σ' : Assign} {v b : Nat} (hrec : v = maxErrOf (ex2 t σ) m2) (hbyte : byteEq t t')
    (ha : agree D σ σ' = true) (hv : v ≤ b) : maxErrOf (ex2 t' σ') m2 ≤ b := by
  unfold byteEq at hbyte; subst hbyte
  rw [← maxErrOf_congr (hD σ σ' ha), ← hrec]; exact hv

/-! ## Counterexamples (REORDEREXEC, SEMRUN and their reverse) -/

theorem execT_A : maxErrOf (execT tA) m2 = 0 := by decide +kernel
theorem execT_A' : maxErrOf (execT tA') m2 = 1 := by decide +kernel
theorem execT_B : maxErrOf (execT tB) m2 = 1 := by decide +kernel

theorem not_orderInv : ¬ OrderInv execT := fun h => by
  have := congrFun (h tA tA' strict_byte_norm.1) 3
  revert this; decide +kernel

theorem not_faithful : ¬ Faithful execT := fun h => by
  cases hm : meaning tA' with
  | none => revert hm; decide +kernel
  | some f =>
    have h1 := congrFun (h tA' f hm) 3
    have h2 : f 3 = 8 := by
      have : (meaning tA').map (· 3) = some 8 := by decide +kernel
      rw [hm] at this; exact Option.some.inj this
    revert h1; rw [h2]; decide +kernel

/-- **run_norm_needs_assumption** [eval]: REORDEREXEC. An exhaustive run of A observing 0 (true),
carried to A′ along normEq, is false: `execT A′` has error 1. -/
theorem run_norm_needs_assumption : normEq tA tA' ∧ ExhT execT tA 0 ∧ ¬ ExhT execT tA' 0 ∧
    ¬ OrderInv execT := by
  refine ⟨strict_byte_norm.1, execT_A.symm, ?_, not_orderInv⟩
  unfold ExhT; rw [execT_A']; decide

/-- **run_sem_fails** [eval]: SEMRUN. An exhaustive run of A observing 0, carried to B along
semEq, is false: `execT B` has error 1. -/
theorem run_sem_fails : semEq tA tB ∧ ExhT execT tA 0 ∧ ¬ ExhT execT tB 0 ∧
    ¬ Faithful execT := by
  refine ⟨strict_norm_sem.1, execT_A.symm, ?_, not_faithful⟩
  unfold ExhT; rw [execT_B]; decide

/-- **smp_norm_needs_assumption** [eval]: REORDEREXEC-R. A sampled run of A′ at x = 3 observing 1
(a true lower bound) carried to A along normEq is false as a lower bound, since A's largest error
is 0; so is the exhaustive run of A′ (maximum 1) carried to A. -/
theorem smp_norm_needs_assumption : normEq tA' tA ∧
    (execT tA' 3 = m2 3 + 1 ∧ SmpT execT tA' 1 ∧ ¬ SmpT execT tA 1) ∧
    (ExhT execT tA' 1 ∧ ¬ ExhT execT tA 1) := by
  refine ⟨strict_byte_norm.1.symm, ⟨by decide +kernel, ?_, ?_⟩, execT_A'.symm, ?_⟩
  · unfold SmpT; rw [execT_A']; decide
  · unfold SmpT; rw [execT_A]; decide
  · unfold ExhT; rw [execT_A]; decide

/-- **smp_sem_fails** [eval]: SEMRUN-R. A sampled run of B at x = 5 observing 1 (true) carried to
A along semEq is false as a lower bound; so is the exhaustive run of B carried to A. -/
theorem smp_sem_fails : semEq tB tA ∧
    (execT tB 5 = m2 5 + 1 ∧ SmpT execT tB 1 ∧ ¬ SmpT execT tA 1) ∧
    (ExhT execT tB 1 ∧ ¬ ExhT execT tA 1) := by
  refine ⟨(semEq_iff _ _).2 (by decide +kernel), ⟨by decide +kernel, ?_, ?_⟩, execT_B.symm, ?_⟩
  · unfold SmpT; rw [execT_B]; decide
  · unfold SmpT; rw [execT_A]; decide
  · unfold ExhT; rw [execT_A]; decide

/-- **digest_not_subject** [eval]: LIB (finding 2). A and C have the same digest of `main` and are
related by none of the three relations: their meanings differ at 0. -/
theorem digest_not_subject : digest tA "main" = digest tC "main" ∧ ¬ byteEq tA tC ∧
    ¬ normEq tA tC ∧ ¬ semEq tA tC := by
  refine ⟨by decide +kernel, by unfold byteEq tA tC; decide +kernel, ?_,
    fun h => absurd ((semEq_iff _ _).1 h) (by decide +kernel)⟩
  unfold normEq; rw [normS_A, normS_C]; decide +kernel

/-! ## The carry rule and its cells -/

inductive Rel where
  | byte
  | norm
  | sem
  deriving DecidableEq, Repr

inductive Verdict where
  | yes
  | withAssumption (n : String)
  | no
  deriving DecidableEq, Repr

/-- The registered carry table. Estimates are not studied; they carry along bytes only. -/
def carryRule : Kind → Rel → Verdict
  | .proof, _ => .yes
  | _, .byte => .yes
  | .exhaustiveRun, .norm => .withAssumption "tool:order-invariant"
  | .sampledRun, .norm => .withAssumption "tool:order-invariant"
  | _, _ => .no

theorem carry_proof_byte : carryRule .proof .byte = .yes ∧
    ∀ t t' acc, byteEq t t' → PrfT t acc → PrfT t' acc :=
  ⟨rfl, fun _ _ _ => proof_carry_byte⟩
theorem carry_proof_norm : carryRule .proof .norm = .yes ∧
    ∀ t t' acc, normEq t t' → PrfT t acc → PrfT t' acc :=
  ⟨rfl, fun _ _ _ => proof_carry_norm⟩
theorem carry_proof_sem : carryRule .proof .sem = .yes ∧
    ∀ t t' acc, semEq t t' → PrfT t acc → PrfT t' acc :=
  ⟨rfl, fun _ _ _ => proof_carry_sem⟩
theorem carry_exh_byte : carryRule .exhaustiveRun .byte = .yes ∧
    ∀ ex t t' v, byteEq t t' → ExhT ex t v → ExhT ex t' v :=
  ⟨rfl, fun ex _ _ _ h => (run_carry_byte ex h).1⟩
theorem carry_exh_norm : carryRule .exhaustiveRun .norm = .withAssumption "tool:order-invariant" ∧
    (∀ ex, OrderInv ex → ∀ t t' v, normEq t t' → ExhT ex t v → ExhT ex t' v) ∧
    (normEq tA tA' ∧ ExhT execT tA 0 ∧ ¬ ExhT execT tA' 0) :=
  ⟨rfl, fun ex hi _ _ _ h => (run_carry_norm ex hi h).1, run_norm_needs_assumption.1,
    run_norm_needs_assumption.2.1, run_norm_needs_assumption.2.2.1⟩
theorem carry_exh_sem : carryRule .exhaustiveRun .sem = .no ∧
    (semEq tA tB ∧ ExhT execT tA 0 ∧ ¬ ExhT execT tB 0) :=
  ⟨rfl, run_sem_fails.1, run_sem_fails.2.1, run_sem_fails.2.2.1⟩
theorem carry_smp_byte : carryRule .sampledRun .byte = .yes ∧
    ∀ ex t t' v, byteEq t t' → SmpT ex t v → SmpT ex t' v :=
  ⟨rfl, fun ex _ _ _ h => (run_carry_byte ex h).2⟩
theorem carry_smp_norm : carryRule .sampledRun .norm = .withAssumption "tool:order-invariant" ∧
    (∀ ex, OrderInv ex → ∀ t t' v, normEq t t' → SmpT ex t v → SmpT ex t' v) ∧
    (normEq tA' tA ∧ SmpT execT tA' 1 ∧ ¬ SmpT execT tA 1) :=
  ⟨rfl, fun ex hi _ _ _ h => (run_carry_norm ex hi h).2, smp_norm_needs_assumption.1,
    smp_norm_needs_assumption.2.1.2.1, smp_norm_needs_assumption.2.1.2.2⟩
theorem carry_smp_sem : carryRule .sampledRun .sem = .no ∧
    (semEq tB tA ∧ SmpT execT tB 1 ∧ ¬ SmpT execT tA 1) :=
  ⟨rfl, smp_sem_fails.1, smp_sem_fails.2.1.2.1, smp_sem_fails.2.1.2.2⟩

/-! ## Mutants of Q2 -/

/-- `MnormStmt`: the normalisation also sorts the statements within a function. -/
def stmtRank : Stmt → Nat
  | .inc => 0
  | .dbl => 1
  | .half => 2
  | .call _ => 3

def normLineM (l : String) : Option (List Char × List Stmt) :=
  (parseLine l).map fun p => (p.1, p.2.mergeSort fun a b => decide (stmtRank a ≤ stmtRank b))

def normEqM (t t' : Text) : Prop := (normS t).map normLineM = (normS t').map normLineM

/-- `MrunSem`: runs carried along semantic identity. -/
def carryMrunSem (k : Kind) (r : Rel) : Verdict :=
  if r = .sem ∧ k ≠ .proof then .yes else carryRule k r

/-- `MrunNorm`: runs carried along normalised identity without naming the assumption. -/
def carryMrunNorm (k : Kind) (r : Rel) : Verdict :=
  if r = .norm ∧ k ≠ .proof then .yes else carryRule k r

/-- `Mdigest`: any evidence carried along equality of the digest of `main`. -/
def digestEq (t t' : Text) : Prop := digest t "main" = digest t' "main"

/-- **kill_MdupFirst.** DUP: the two texts are normEq; `meaning` rejects both; under the mutant
both parse, D₁ meaning x + 1 and D₂ meaning 2x, which differ at 0 and at 2 (and agree at 1). -/
theorem kill_MdupFirst : normEq tD1 tD2 ∧ (meaning tD1).isNone = true ∧
    (meaning tD2).isNone = true ∧
    (meaningDF tD1).map (· 0) = some 1 ∧ (meaningDF tD2).map (· 0) = some 0 ∧
    (meaningDF tD1).map (· 2) = some 3 ∧ (meaningDF tD2).map (· 2) = some 4 ∧
    (meaningDF tD1).map (· 1) = some 2 ∧ (meaningDF tD2).map (· 1) = some 2 := by
  refine ⟨by unfold normEq; rw [normS_D1, normS_D2], ?_⟩
  decide +kernel

/-- **kill_MnormStmt.** STMT: not normEq, normEq under the mutant, and the meanings differ at 0. -/
theorem kill_MnormStmt : ¬ normEq tS1 tS2 ∧ normEqM tS1 tS2 ∧
    (meaning tS1).map (· 0) = some 2 ∧ (meaning tS2).map (· 0) = some 1 := by
  refine ⟨by unfold normEq; rw [normS_S1, normS_S2]; decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  unfold normEqM
  rw [normS_S1, normS_S2]
  have h1 : parseLine "main=inc;dbl" = some (mainName, [.inc, .dbl]) := by decide +kernel
  have h2 : parseLine "main=dbl;inc" = some (mainName, [.dbl, .inc]) := by decide +kernel
  simp (config := { decide := true }) only [List.map_cons, List.map_nil, normLineM, h1, h2,
    Option.map_some, List.mergeSort_pair, stmtRank, ite_true, ite_false]

/-- **kill_Mdigest.** LIB: the digests of `main` agree, a proof that A is exact holds, and it
does not hold of C; the real rule relates A and C by none of its three relations. -/
theorem kill_Mdigest : digestEq tA tC ∧ PrfT tA 0 ∧ ¬ PrfT tC 0 ∧
    ¬ byteEq tA tC ∧ ¬ normEq tA tC ∧ ¬ semEq tA tC := by
  obtain ⟨hd, hb, hn, hs⟩ := digest_not_subject
  refine ⟨hd, ?_, ?_, hb, hn, hs⟩
  · cases hm : meaning tA with
    | none => exact absurd hm (by decide +kernel)
    | some f =>
      refine ⟨f, hm, ?_⟩
      have : (meaning tA).map (fun g => maxErrOf g m2) = some 0 := by decide +kernel
      rw [hm] at this
      exact Nat.le_of_eq (Option.some.inj this)
  · rintro ⟨f, hf, hacc⟩
    have : (meaning tC).map (fun g => maxErrOf g m2) = some 124 := by decide +kernel
    rw [hf] at this
    have h124 : maxErrOf f m2 = 124 := Option.some.inj this
    omega

/-- **kill_MrunSem.** SEMRUN (exhaustive, forward) and SEMRUN-R (sampled, reverse) are carried by
the mutant and are false; the real rule says `no` for both. -/
theorem kill_MrunSem : carryMrunSem .exhaustiveRun .sem = .yes ∧
    carryMrunSem .sampledRun .sem = .yes ∧ carryRule .exhaustiveRun .sem = .no ∧
    carryRule .sampledRun .sem = .no ∧
    (semEq tA tB ∧ ExhT execT tA 0 ∧ ¬ ExhT execT tB 0) ∧
    (semEq tB tA ∧ SmpT execT tB 1 ∧ ¬ SmpT execT tA 1) :=
  ⟨rfl, rfl, rfl, rfl, carry_exh_sem.2, carry_smp_sem.2⟩

/-- **kill_MrunNorm.** REORDEREXEC (exhaustive, forward) and REORDEREXEC-R (sampled, reverse) are
carried by the mutant without the assumption and are false; the real rule names
`tool:order-invariant`, which `execT` violates. -/
theorem kill_MrunNorm : carryMrunNorm .exhaustiveRun .norm = .yes ∧
    carryMrunNorm .sampledRun .norm = .yes ∧
    carryRule .exhaustiveRun .norm = .withAssumption "tool:order-invariant" ∧
    carryRule .sampledRun .norm = .withAssumption "tool:order-invariant" ∧
    (normEq tA tA' ∧ ExhT execT tA 0 ∧ ¬ ExhT execT tA' 0) ∧
    (normEq tA' tA ∧ SmpT execT tA' 1 ∧ ¬ SmpT execT tA 1) ∧ ¬ OrderInv execT :=
  ⟨rfl, rfl, rfl, rfl, carry_exh_norm.2.2, carry_smp_norm.2.2, not_orderInv⟩

/-- Under `MdupFirst`, `norm_imp_sem` fails: DUP is a counterexample. -/
theorem norm_imp_sem_fails_dupFirst : ¬ ∀ t t', normEq t t' → (meaningDF t).isSome = true →
    ∃ f f', meaningDF t = some f ∧ meaningDF t' = some f' ∧ ∀ x ∈ R, f x = f' x := by
  intro h
  obtain ⟨f, f', h1, h2, h3⟩ := h tD1 tD2 kill_MdupFirst.1 (by decide +kernel)
  have e1 := kill_MdupFirst.2.2.2.1
  have e2 := kill_MdupFirst.2.2.2.2.1
  rw [h1] at e1; rw [h2] at e2
  have := h3 0 (by decide)
  simp only [Option.map_some, Option.some.injEq] at e1 e2
  omega

/-! ## KENV_carried (Q2/Q4) -/

/-- A run value carried along normEq: its claim names the assumption. -/
def carE : Evid scale W := runE (ct hFixed (.within 1) 0 65535 ["tool:order-invariant"]) idF wfW
def carV2 : Valued2 scale W := ⟨"fixedCarried", hFixed, wordConvention, [carE], tied_one rfl rfl⟩
def carUse : Use W := useOf 0 65535 ["tool:order-invariant"]

/-- **KENV_carried.** The carried value reaches the candidate and is excluded at the assurance
step, with exactly the profile entry of its claim. -/
theorem KENV_carried : (carV2.toCandidate carUse rfl).values = [(maxErrorObserved, 1)] ∧
    exclusions (bound maxErrorObserved 1)
        ((carV2.toCandidate carUse rfl).facts (carV2.profile carUse)) =
      [.unmetAssurance
        [⟨carE.claim.id, .tested, some fixedSubject, some (rangeOf ["x"] [⟨0, 65535⟩])⟩]] := by
  decide +kernel

end EvidenceContracts.Location
