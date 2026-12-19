import F3.Registry
import F3.Emit
import F3.M3.Boundary

/-!
# Case A: the M3 `Int` model, its 1-word and 2-word realizations, selected by input range

Reused unchanged from takakazu a5f3a24 (`F3/M3/*`, import lines only changed; `out/m3-copy.diff`):
the model `sum4` at `Int`, `r2Word`/`r2Program` (one word), `r3Word`/`r3Program` (two words),
the domains `Dom 32`/`Dom 64`, and the lemmas `r2Program_agrees`, `r3Program_agrees`,
`dom32_of_fits30`, `dom64_of_fits62`, `dom64_of_dom32`, `enc32_toInt`.

New here:
* `sum4V`, a named adapter of the model to one argument. The M3 model `@sum4 Int Int.instAdd` is
  an application with an implicit type and an instance argument, and the registry binds a model
  by constant name only, so it cannot be registered directly (pinned below). This is a finding,
  not a silent workaround.
* Three realizations, each defined *through* the code that would be emitted: `oneWord` evaluates
  `r2Program`, `twoWords` evaluates `r3Program`, and `oneWordChecked` adds words with a checked
  signed-overflow test and returns the failure `overflow` (kind `realization`) at run time.
* Needs are declared input ranges (every input fits `n` signed bits).
* Refusal at selection time (no realization covers 64-bit inputs) has the kind
  `Refusal.Kind.capability`; refusal at run time is the declared outcome `Outcome.err "overflow"`
  with `FailureKind.realization`. They are different types and are recorded apart.
-/

namespace F3.CaseA

open LeanNativeFrontend.M3 LeanNativeFrontend.Models Evidentc Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

/-! ## The model, as a named constant -/

/-- The M3 model `sum4` at `Int`, on one argument (an adapter: it calls `sum4`, it does not copy it). -/
def sum4V (v : V) : Int := sum4 v.1 v.2.1 v.2.2.1 v.2.2.2

def dom (n : Nat) (v : V) : Bool := decide (Dom n v.1 v.2.1 v.2.2.1 v.2.2.2)
def fitsAll (n : Nat) (v : V) : Bool :=
  decide (Fits n v.1 ∧ Fits n v.2.1 ∧ Fits n v.2.2.1 ∧ Fits n v.2.2.2)

def claimOf (ev scope : String) : Claim :=
  { id := "sum4_int", status := .proven, evidence := ev, scope, premises := [], assumptions := [] }

/-! ## Three realizations -/

/-- One word: evaluates `r2Program` on the encoded inputs. No check at run time. -/
def oneWord : Realization V Int Unit where
  name := "oneWord"
  claim := claimOf "LeanNativeFrontend.M3.r2Program_agrees" "Dom 32"
  decl := { space := dom 32, failures := [], success := fun v x => x == sum4V v,
            successWitness := some ((0, 0, 0, 0), 0) }
  impl v := match r2Program.eval [enc32 v.1, enc32 v.2.1, enc32 v.2.2.1, enc32 v.2.2.2] with
    | some w => .ok w.toInt
    | none => .err "arity" ()

/-- Two words: evaluates `r3Program` on the encoded inputs. No check at run time. -/
def twoWords : Realization V Int Unit where
  name := "twoWords"
  claim := claimOf "LeanNativeFrontend.M3.r3Program_agrees" "Dom 64"
  decl := { space := dom 64, failures := [], success := fun v x => x == sum4V v,
            successWitness := some ((0, 0, 0, 0), 0) }
  impl v := match r3Program.eval (W2.args (.ofInt v.1) (.ofInt v.2.1) (.ofInt v.2.2.1) (.ofInt v.2.2.2)) with
    | some [h, l] => .ok (W2.val ⟨h, l⟩)
    | _ => .err "arity" ()

/-- A word addition that refuses on signed overflow (Lean core's `BitVec.saddOverflow`). -/
def addChecked (x y : BitVec 32) : Option (BitVec 32) :=
  if BitVec.saddOverflow x y then none else some (x + y)

def chk (a b c d : BitVec 32) : Option (BitVec 32) :=
  (addChecked a b).bind fun s1 => (addChecked s1 c).bind fun s2 => addChecked s2 d

def overflowCase : FailureCase V Unit :=
  { name := "overflow", kind := .realization, applies := fun v => !dom 32 v, payload := fun _ => (),
    witness := (2 ^ 31 - 1, 1, 0, 0) }

/-- One word, checked: inputs that fit 32 bits; an intermediate sum that leaves 32 bits is
reported as the failure `overflow` **at run time**. -/
def oneWordChecked : Realization V Int Unit where
  name := "oneWordChecked"
  claim := claimOf "F3.CaseA.oneWordChecked_rel" "inputs fit 32 bits; overflow reported"
  decl := { space := fitsAll 32, failures := [overflowCase], success := fun v x => x == sum4V v,
            successWitness := some ((0, 0, 0, 0), 0) }
  impl v := match chk (enc32 v.1) (enc32 v.2.1) (enc32 v.2.2.1) (enc32 v.2.2.2) with
    | some w => .ok w.toInt
    | none => .err "overflow" ()

/-! ## Proofs -/

theorem oneWord_impl {v : V} (h : dom 32 v = true) : oneWord.impl v = .ok (sum4V v) := by
  obtain ⟨a, b, c, d⟩ := v
  have := r2Program_agrees (of_decide_eq_true h)
  simp only [oneWord]
  revert this
  cases r2Program.eval [enc32 a, enc32 b, enc32 c, enc32 d] <;> simp [sum4V]

theorem twoWords_impl {v : V} (h : dom 64 v = true) : twoWords.impl v = .ok (sum4V v) := by
  obtain ⟨a, b, c, d⟩ := v
  obtain ⟨w, hw, hv⟩ := r3Program_agrees (of_decide_eq_true h)
  simp only [twoWords, hw, sum4V, ← hv]

theorem toInt_add_fits {x y : BitVec 32} (h : Fits 32 (x.toInt + y.toInt)) :
    (x + y).toInt = x.toInt + y.toInt :=
  BitVec.toInt_add_of_not_saddOverflow (by simp only [BitVec.saddOverflow]; simp; omega)

theorem addChecked_eq (x y : BitVec 32) :
    addChecked x y = if Fits 32 (x.toInt + y.toInt) then some (x + y) else none := by
  unfold addChecked BitVec.saddOverflow
  by_cases h : Fits 32 (x.toInt + y.toInt)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true (by simp only [Fits] at h; simp; omega))]

/-- The checked chain on words: the sum of their values when every partial sum fits, else `none`. -/
theorem chk_words (x y z w : BitVec 32) :
    (chk x y z w).map BitVec.toInt =
      if Fits 32 (x.toInt + y.toInt) ∧ Fits 32 (x.toInt + y.toInt + z.toInt) ∧
          Fits 32 (x.toInt + y.toInt + z.toInt + w.toInt)
      then some (x.toInt + y.toInt + z.toInt + w.toInt) else none := by
  simp only [chk, addChecked_eq]
  by_cases h1 : Fits 32 (x.toInt + y.toInt)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), Option.bind_some, toInt_add_fits h1]
    by_cases h2 : Fits 32 (x.toInt + y.toInt + z.toInt)
    · have e2 : (x + y + z).toInt = x.toInt + y.toInt + z.toInt := by
        rw [toInt_add_fits (by rw [toInt_add_fits h1]; exact h2), toInt_add_fits h1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2), Option.bind_some, e2]
      by_cases h3 : Fits 32 (x.toInt + y.toInt + z.toInt + w.toInt)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), Option.map_some,
          toInt_add_fits (by rw [e2]; exact h3), e2, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2, h3⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false (fun h => h3 h.2.2))]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), Option.bind_none,
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 h.2.1))]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), Option.bind_none,
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 h.1))]; rfl

/-- The checked chain on inputs that fit: the model's value on `Dom 32`, `none` outside. -/
theorem chk_spec {a b c d : Int} (ha : Fits 32 a) (hb : Fits 32 b) (hc : Fits 32 c) (hd : Fits 32 d) :
    (chk (enc32 a) (enc32 b) (enc32 c) (enc32 d)).map BitVec.toInt =
      if Dom 32 a b c d then some (sum4 a b c d) else none := by
  rw [chk_words, enc32_toInt ha, enc32_toInt hb, enc32_toInt hc, enc32_toInt hd]
  by_cases h : Fits 32 (a + b) ∧ Fits 32 (a + b + c) ∧ Fits 32 (a + b + c + d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, hb, hc, hd, h⟩)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (fun hD => h hD.2.2.2.2))]

theorem oneWordChecked_impl {v : V} (h : fitsAll 32 v = true) :
    oneWordChecked.impl v = if dom 32 v then .ok (sum4V v) else .err "overflow" () := by
  obtain ⟨a, b, c, d⟩ := v
  obtain ⟨ha, hb, hc, hd⟩ := of_decide_eq_true h
  have hs := chk_spec ha hb hc hd
  simp only [oneWordChecked, dom, sum4V]
  by_cases hD : Dom 32 a b c d
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hD)] at hs
    simp only [show decide (Dom 32 a b c d) = true from decide_eq_true hD, ↓reduceIte]
    revert hs
    cases chk (enc32 a) (enc32 b) (enc32 c) (enc32 d) with
    | none => intro hs; exact nomatch hs
    | some w => intro hs; simp only [Option.map_some, Option.some.injEq] at hs; simp only [hs]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hD)] at hs
    simp only [show decide (Dom 32 a b c d) = false from decide_eq_false hD, Bool.false_eq_true, ↓reduceIte]
    revert hs
    cases chk (enc32 a) (enc32 b) (enc32 c) (enc32 d) with
    | none => intro _; rfl
    | some w => intro hs; exact nomatch hs

theorem fits_of_fits30 {x : Int} (h : Fits 30 x) : Fits 32 x := by simp only [Fits] at *; omega

theorem dom32_of_fitsAll30 {v : V} (h : fitsAll 30 v = true) : dom 32 v = true := by
  obtain ⟨ha, hb, hc, hd⟩ := of_decide_eq_true h
  exact decide_eq_true (dom32_of_fits30 ha hb hc hd)

@[f3_realizes sum4V] theorem oneWord_rel : Realizes sum4V oneWord Rel.exact := by
  intro v hv x hx; rw [oneWord_impl hv, Outcome.ok.injEq] at hx; exact hx.symm

@[f3_realizes sum4V] theorem twoWords_rel : Realizes sum4V twoWords Rel.exact := by
  intro v hv x hx; rw [twoWords_impl hv, Outcome.ok.injEq] at hx; exact hx.symm

@[f3_realizes sum4V] theorem oneWordChecked_rel : Realizes sum4V oneWordChecked Rel.exact := by
  intro v hv x hx
  rw [oneWordChecked_impl hv] at hx
  split at hx
  · exact (Outcome.ok.inj hx).symm
  · cases hx

theorem oneWord_sound : oneWord.Sound := by
  refine ⟨fun _ hv _ _ he => ?_, fun v hv x hx => ?_⟩
  · rw [oneWord_impl hv] at he; exact nomatch he
  · rw [oneWord_impl hv, Outcome.ok.injEq] at hx; subst hx
    simp [oneWord, Decl.expected, firstCase]

theorem twoWords_sound : twoWords.Sound := by
  refine ⟨fun _ hv _ _ he => ?_, fun v hv x hx => ?_⟩
  · rw [twoWords_impl hv] at he; exact nomatch he
  · rw [twoWords_impl hv, Outcome.ok.injEq] at hx; subst hx
    simp [twoWords, Decl.expected, firstCase]

theorem oneWordChecked_sound : oneWordChecked.Sound := by
  refine ⟨fun v hv n e he => ?_, fun v hv x hx => ?_⟩
  · rw [oneWordChecked_impl hv] at he
    by_cases hD : dom 32 v = true
    · simp [hD] at he
    · simp only [hD, Bool.false_eq_true, ↓reduceIte, Outcome.err.injEq] at he
      obtain ⟨rfl, -⟩ := he
      cases e
      simp [oneWordChecked, Decl.expected, firstCase, overflowCase, hD]
  · rw [oneWordChecked_impl hv] at hx
    by_cases hD : dom 32 v = true
    · simp only [hD, ↓reduceIte, Outcome.ok.injEq] at hx; subst hx
      simp [oneWordChecked, Decl.expected, firstCase, overflowCase, hD]
    · simp [hD] at hx

/-! ## Needs: declared input ranges -/

def needRange (name : String) (n : Nat) (failures : List (String × FailureKind)) : Need V Int :=
  { name, req := ⟨fitsAll n, failures, true⟩, accept := fun v x => x == sum4V v, status := .proven }

/-- Every input fits 30 signed bits. -/
def need30 := needRange "fits/30" 30 []
/-- Every input fits 62 signed bits. -/
def need62 := needRange "fits/62" 62 []
/-- Every input fits 32 signed bits; the failure `overflow` is allowed (reported at run time). -/
def need32o := needRange "fits/32/overflow" 32 [("overflow", .realization)]
/-- Every input fits 64 signed bits; no failure allowed. No realization covers it. -/
def need64 := needRange "fits/64" 64 []

@[f3_compat] theorem oneWord_compat30 : Compatible need30 oneWord where
  covers _ h := dom32_of_fitsAll30 h
  failures _ _ _ h := by simp [oneWord, firstCase] at h
  accuracy _ _ _ _ h := h
  status := by decide

@[f3_compat] theorem twoWords_compat30 : Compatible need30 twoWords where
  covers _ h := by
    have := of_decide_eq_true (dom32_of_fitsAll30 h)
    exact decide_eq_true (dom64_of_dom32 this)
  failures _ _ _ h := by simp [twoWords, firstCase] at h
  accuracy _ _ _ _ h := h
  status := by decide

@[f3_compat] theorem twoWords_compat62 : Compatible need62 twoWords where
  covers _ h := by
    obtain ⟨ha, hb, hc, hd⟩ := of_decide_eq_true h
    exact decide_eq_true (dom64_of_fits62 ha hb hc hd)
  failures _ _ _ h := by simp [twoWords, firstCase] at h
  accuracy _ _ _ _ h := h
  status := by decide

@[f3_compat] theorem oneWordChecked_compat32o : Compatible need32o oneWordChecked where
  covers _ h := h
  failures v _ c h := by
    simp only [oneWordChecked, firstCase, overflowCase] at h
    split at h
    · cases h; simp [need32o, needRange]
    · simp at h
  accuracy _ _ _ _ h := h
  status := by decide

/-! ## Plans: one line per (model, need) -/

/--
info: plan `F3.CaseA.plan30`: F3.CaseA.sum4V for F3.CaseA.need30 uses F3.CaseA.oneWord under Rel.exact; other registered candidates: [F3.CaseA.twoWords]
-/
#guard_msgs in
@[f3_plan] def plan30 : Candidate sum4V need30 :=
  ⟨oneWord, Rel.exact, oneWord_rel, oneWord_sound, oneWord_compat30⟩

/--
info: plan `F3.CaseA.plan62`: F3.CaseA.sum4V for F3.CaseA.need62 uses F3.CaseA.twoWords under Rel.exact; other registered candidates: []
-/
#guard_msgs in
@[f3_plan] def plan62 : Candidate sum4V need62 :=
  ⟨twoWords, Rel.exact, twoWords_rel, twoWords_sound, twoWords_compat62⟩

/--
info: plan `F3.CaseA.plan32o`: F3.CaseA.sum4V for F3.CaseA.need32o uses F3.CaseA.oneWordChecked under Rel.exact; other registered candidates: []
-/
#guard_msgs in
@[f3_plan] def plan32o : Candidate sum4V need32o :=
  ⟨oneWordChecked, Rel.exact, oneWordChecked_rel, oneWordChecked_sound, oneWordChecked_compat32o⟩

/-! ## Refusal at selection time: no realization covers 64-bit inputs -/

-- The consumer reads no plan, and the automatic choice finds no candidate.
/--
info: "refused (capability): no plan"
-/
#guard_msgs in
#eval R.planFor ``sum4V ``need64
/--
info: "refused (capability): no registered candidate"
-/
#guard_msgs in
#eval R.autoSelect ``sum4V ``need64

-- A plan that cites the 62-bit compatibility for the 64-bit need does not type-check.
/--
error: Application type mismatch: The argument
  twoWords_compat62
has type
  Compatible need62 twoWords
but is expected to have type
  Compatible need64 twoWords
in the application
  { real := twoWords, rel := Rel.exact, relOk := twoWords_rel, sound := twoWords_sound, compat := twoWords_compat62 }
-/
#guard_msgs in
def plan64wrong : Candidate sum4V need64 :=
  ⟨twoWords, Rel.exact, twoWords_rel, twoWords_sound, twoWords_compat62⟩

/-- `twoWords` is not compatible with `need64`: `(2^63 - 1, 1, 0, 0)` is in the need's space and
outside the realization's (kernel-decided). -/
theorem twoWords_not_compat64 : ¬ Compatible need64 twoWords := fun h =>
  absurd (h.covers (2 ^ 63 - 1, 1, 0, 0) (by decide)) (by decide)

theorem oneWord_not_compat64 : ¬ Compatible need64 oneWord := fun h =>
  absurd (h.covers (2 ^ 31, 0, 0, 0) (by decide)) (by decide)

theorem oneWordChecked_not_compat64 : ¬ Compatible need64 oneWordChecked := fun h =>
  absurd (h.covers (2 ^ 32, 0, 0, 0) (by decide)) (by decide)

/-! ## Refusal at run time: the checked realization reports `overflow` -/

/-- `(2^31 - 1) + 1` is in `need32o`'s space (each input fits 32 bits) and leaves 32 bits. -/
theorem runtime_refusal :
    need32o.req.space (2 ^ 31 - 1, 1, 0, 0) = true ∧
      oneWordChecked.impl (2 ^ 31 - 1, 1, 0, 0) = .err "overflow" () ∧
      twoWords.impl (2 ^ 31 - 1, 1, 0, 0) = .ok (2 ^ 31) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [oneWordChecked_impl (by decide)]; decide
  · rw [twoWords_impl (by decide)]; decide

-- The same at run time of the compiled Lean code.
/--
info: (Evidentc.Outcomes.Outcome.err "overflow" (), Evidentc.Outcomes.Outcome.ok 2147483647)
-/
#guard_msgs in
#eval (oneWordChecked.impl (2 ^ 31 - 1, 1, 0, 0), oneWordChecked.impl (2 ^ 30, 2 ^ 30 - 1, 0, 0))

/-- The two refusals are of different types: selection refuses with a `Refusal.Kind`
(`capability`), run time with a declared failure whose kind is a `FailureKind` (`realization`). -/
theorem refusal_kinds :
    (overflowCase.kind = FailureKind.realization) ∧ ((need32o.req.failures).lookup "overflow" = some .realization) :=
  ⟨rfl, rfl⟩

/-! ## The parametric M3 model cannot be registered (finding) -/

theorem oneWord_rel_sum4 :
    Realizes (fun v : V => @sum4 Int Int.instAdd v.1 v.2.1 v.2.2.1 v.2.2.2) oneWord Rel.exact :=
  oneWord_rel

/--
error: refused (capability): `F3.CaseA.oneWord_rel_sum4` relates its realization to `fun v =>
  sum4 v.fst v.snd.fst v.snd.snd.fst v.snd.snd.snd`, not to `LeanNativeFrontend.Models.sum4`
-/
#guard_msgs in
attribute [f3_realizes sum4] oneWord_rel_sum4

/-! ## Code, per plan: the program inside the planned realization, lowered by Evidentc -/

/--
info: // F3.CaseA.oneWord via LeanNativeFrontend.M3.r2Program (Evidentc.Ir.Program)
pub fn sum4_30(a: u32, b: u32, c: u32, d: u32) -> u32 {
    a.wrapping_add(b).wrapping_add(c).wrapping_add(d)
}
-/
#guard_msgs in
#eval Emit.printPlan ``sum4V ``need30 .rust "sum4_30"
/--
info: // F3.CaseA.twoWords via LeanNativeFrontend.M3.r3Program (Evidentc.Ir.ArrayProgram)
pub fn sum4_62(a_hi: u32, a_lo: u32, b_hi: u32, b_lo: u32, c_hi: u32, c_lo: u32, d_hi: u32, d_lo: u32) -> [u32; 2] {
    let s1_lo = a_lo.wrapping_add(b_lo);
    let s1_hi = a_hi.wrapping_add(b_hi).wrapping_add(if s1_lo < a_lo { 1u32 } else { 0u32 });
    let s2_lo = s1_lo.wrapping_add(c_lo);
    let s2_hi = s1_hi.wrapping_add(c_hi).wrapping_add(if s2_lo < s1_lo { 1u32 } else { 0u32 });
    let s3_lo = s2_lo.wrapping_add(d_lo);
    [s2_hi.wrapping_add(d_hi).wrapping_add(if s3_lo < s2_lo { 1u32 } else { 0u32 }), s3_lo]
}
-/
#guard_msgs in
#eval Emit.printPlan ``sum4V ``need62 .rust "sum4_62"
/--
info: refused (capability): the realization F3.CaseA.oneWordChecked contains no lowerable code
-/
#guard_msgs in
#eval Emit.printPlan ``sum4V ``need32o .rust "sum4_32o"
/--
info: refused (capability): no plan
-/
#guard_msgs in
#eval Emit.printPlan ``sum4V ``need64 .rust "sum4_64"

end F3.CaseA
