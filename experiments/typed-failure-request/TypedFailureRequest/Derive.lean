import ModelFrontend
import Evidentc.Outcomes

/-!
# The failures of a model, its declaration, and its two programs

A model of the frontend's term language (`ModelFrontend.Model`) denotes a total function: its
`a / b` is `BitVec.udiv`, `0` for `b = 0`. Here a division or a remainder by a zero divisor
fails instead, with the name `zeroDivisor` and the dividend as its payload. Evaluation is left
to right and the first failure is the outcome (`Exp.run`, `Body.run`; a `let` fails when its
expression does).

`Model.decl` is the declaration of `Evidentc.Outcomes` derived from the model: its space is
the argument lists of the length of the parameters, its one failure (only when the model has a
division or a remainder) is `zeroDivisor`, of kind `mathematical`, where `Model.run` fails, with
its payload, and a success value is the model's denotation. Its witnesses are searched for
among a fixed list of inputs (`candidates`).

`gen` writes, for an expression, an IR expression of its status (`none` when it has no
division and cannot fail) and one of its value, which is the payload where it fails. Each
divisor `d` of the value is `select(d == 0, 1, d)` (`nz`), which `Expr.nonZero` admits; "`d` is
zero" in the status is `((d - 1) & ~d) >> 31` (`isZero`), with no `select`. `gen_holds` proves,
for every expression, that both return what `Exp.run` gives.
-/

namespace TypedFailureRequest

open Evidentc Evidentc.Ir Evidentc.Outcomes ModelFrontend

abbrev W := BitVec 32

/-- The outcome of an evaluation: a value, or the payload of the first failure. -/
abbrev Res := Except W W

/-- `0` for a value, `1` for a failure. -/
def Res.status : Res → W
  | .ok _ => 0
  | .error _ => 1

/-- The value, or the payload of the failure. -/
def Res.word : Res → W
  | .ok v => v
  | .error p => p

/-- An operation that cannot fail, its operands evaluated left to right. -/
def bin (f : W → W → W) (x y : Res) : Res := do
  let a ← x
  let b ← y
  pure (f a b)

/-- A division or remainder: it fails, with the dividend, where the divisor is zero. -/
def chk (f : W → W → W) (x y : Res) : Res := do
  let a ← x
  let b ← y
  if b = 0 then throw a else pure (f a b)

/-- Checked evaluation, with `ρ` the values in scope as in `Exp.denote`. -/
def _root_.ModelFrontend.Exp.run {n : Nat} (ρ : List W) : Exp n → Res
  | .var i _ => pure (lookup ρ i)
  | .lit v => pure v
  | .xor a b => bin (· ^^^ ·) (a.run ρ) (b.run ρ)
  | .and a b => bin (· &&& ·) (a.run ρ) (b.run ρ)
  | .or a b => bin (· ||| ·) (a.run ρ) (b.run ρ)
  | .not a => (a.run ρ).map (~~~ ·)
  | .add a b => bin (· + ·) (a.run ρ) (b.run ρ)
  | .sub a b => bin (· - ·) (a.run ρ) (b.run ρ)
  | .mul a b => bin (· * ·) (a.run ρ) (b.run ρ)
  | .div a b => chk (· / ·) (a.run ρ) (b.run ρ)
  | .rem a b => chk (· % ·) (a.run ρ) (b.run ρ)
  | .shl a k => (a.run ρ).map fun x : W => x <<< k
  | .shr a k => (a.run ρ).map fun x : W => x >>> k
  | .rotl a k => (a.run ρ).map (·.rotateLeft k)
  | .shlBy a b => bin (fun x y => x <<< y) (a.run ρ) (b.run ρ)
  | .shrBy a b => bin (fun x y => x >>> y) (a.run ρ) (b.run ρ)

/-- A `let` fails when its expression fails. -/
def _root_.ModelFrontend.Body.run {n : Nat} : Body n → List W → Res
  | .ret e, ρ => e.run ρ
  | .let_ _ e rest, ρ => do rest.run ((← e.run ρ) :: ρ)

def _root_.ModelFrontend.Model.run (m : Model) (args : List W) : Res := m.body.run args

/-- The expression has a division or a remainder. -/
def _root_.ModelFrontend.Exp.hasDiv {n : Nat} : Exp n → Bool
  | .var _ _ | .lit _ => false
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .shlBy a b | .shrBy a b =>
    a.hasDiv || b.hasDiv
  | .div _ _ | .rem _ _ => true
  | .not a | .shl a _ | .shr a _ | .rotl a _ => a.hasDiv

def _root_.ModelFrontend.Body.hasDiv {n : Nat} : Body n → Bool
  | .ret e => e.hasDiv
  | .let_ _ e rest => e.hasDiv || rest.hasDiv

/-! ## Checked evaluation and the denotation -/

theorem bin_ok {f : W → W → W} {x y : Res} {v : W} (h : bin f x y = .ok v) :
    ∃ a b, x = .ok a ∧ y = .ok b ∧ v = f a b := by
  cases x <;> cases y <;> simp_all [bin, bind, Except.bind, pure, Except.pure]

theorem chk_ok {f : W → W → W} {x y : Res} {v : W} (h : chk f x y = .ok v) :
    ∃ a b, x = .ok a ∧ y = .ok b ∧ v = f a b := by
  cases x <;> cases y <;> simp only [chk, bind, Except.bind, reduceCtorEq] at h
  rename_i a b
  by_cases hb : b = 0 <;> simp_all [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

theorem map_ok {f : W → W} {x : Res} {v : W} (h : x.map f = .ok v) : ∃ a, x = .ok a ∧ v = f a := by
  cases x <;> simp_all [Except.map]

/-- A value of checked evaluation is the denotation. -/
theorem exp_run_ok {n : Nat} (ρ : List W) : ∀ (e : Exp n) {v : W}, e.run ρ = .ok v → v = e.denote ρ
  | .var _ _, _, h | .lit _, _, h => by simp_all [Exp.run, Exp.denote, pure, Except.pure]
  | .xor a b, _, h | .and a b, _, h | .or a b, _, h | .add a b, _, h | .sub a b, _, h
  | .mul a b, _, h | .shlBy a b, _, h | .shrBy a b, _, h => by
    obtain ⟨x, y, hx, hy, rfl⟩ := bin_ok h
    simp [Exp.denote, exp_run_ok ρ a hx, exp_run_ok ρ b hy, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq']
  | .div a b, _, h | .rem a b, _, h => by
    obtain ⟨x, y, hx, hy, rfl⟩ := chk_ok h
    simp [Exp.denote, exp_run_ok ρ a hx, exp_run_ok ρ b hy]
  | .not a, _, h | .shl a _, _, h | .shr a _, _, h | .rotl a _, _, h => by
    obtain ⟨x, hx, rfl⟩ := map_ok h
    simp [Exp.denote, exp_run_ok ρ a hx]

/-- An expression with no division or remainder does not fail. -/
theorem exp_run_noDiv {n : Nat} (ρ : List W) :
    ∀ e : Exp n, e.hasDiv = false → e.run ρ = .ok (e.denote ρ)
  | .var _ _, _ | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h
  | .shlBy a b, h | .shrBy a b, h => by
    simp only [Exp.hasDiv, Bool.or_eq_false_iff] at h
    simp [Exp.run, bin, exp_run_noDiv ρ a h.1, exp_run_noDiv ρ b h.2, Exp.denote, bind,
      Except.bind, pure, Except.pure]
  | .div _ _, h | .rem _ _, h => by simp [Exp.hasDiv] at h
  | .not a, h | .shl a _, h | .shr a _, h | .rotl a _, h => by
    simp only [Exp.hasDiv] at h
    simp [Exp.run, exp_run_noDiv ρ a h, Exp.denote, Except.map]

theorem body_run_ok {n : Nat} : ∀ (b : Body n) (ρ : List W) {v : W},
    b.run ρ = .ok v → v = b.denote ρ
  | .ret e, ρ, _, h => exp_run_ok ρ e h
  | .let_ _ e rest, ρ, _, h => by
    simp only [Body.run, bind, Except.bind] at h
    split at h
    · cases h
    · next x hx => rw [body_run_ok rest _ h, exp_run_ok ρ e hx]; rfl

theorem body_run_noDiv {n : Nat} : ∀ (b : Body n) (ρ : List W),
    b.hasDiv = false → b.run ρ = .ok (b.denote ρ)
  | .ret e, ρ, h => exp_run_noDiv ρ e h
  | .let_ _ e rest, ρ, h => by
    simp only [Body.hasDiv, Bool.or_eq_false_iff] at h
    simp [Body.run, exp_run_noDiv ρ e h.1, body_run_noDiv rest _ h.2, Body.denote, bind,
      Except.bind]

/-! ## The declaration derived from a model -/

/-- The name of the failure. -/
def zeroDivisor : String := "zeroDivisor"

/-- The inputs among which the witnesses are searched for: all zeros, all ones, and all ones
with one zero. -/
def candidates (n : Nat) : List (List W) :=
  [List.replicate n 0, List.replicate n 1] ++
    (List.range n).map fun i => (List.replicate n 1).set i 0

def _root_.ModelFrontend.Model.failWitness (m : Model) : List W :=
  ((candidates m.params.length).find? fun x => (m.run x).status == 1).getD
    (List.replicate m.params.length 0)

def _root_.ModelFrontend.Model.successWitness (m : Model) : Option (List W × W) :=
  ((candidates m.params.length).find? fun x => (m.run x).status == 0).map fun x =>
    (x, m.denote x)

def _root_.ModelFrontend.Model.decl (m : Model) : Decl (List W) W W where
  space x := x.length == m.params.length
  failures := if m.body.hasDiv then
    [⟨zeroDivisor, .mathematical, fun x => (m.run x).status == 1, fun x => (m.run x).word,
      m.failWitness⟩] else []
  success x v := v == m.denote x
  successWitness := m.successWitness

/-- The outcome that the status and the value words stand for. -/
def readback (s v : W) : Outcome W W := if s = 0 then .ok v else .err zeroDivisor v

/-- The outcome that the words of a checked evaluation stand for is admitted by the
declaration. -/
theorem admits_run (m : Model) (x : List W) :
    m.decl.Admits x (readback (m.run x).status (m.run x).word) := by
  cases h : m.run x with
  | ok v =>
    have hv : v = m.denote x := body_run_ok m.body x h
    simp only [readback, Res.status, Res.word, if_true, Decl.Admits, Model.decl, Decl.expected]
    refine ⟨?_, by simp [hv]⟩
    split <;> simp [firstCase, h, Res.status]
  | error p =>
    have hd : m.body.hasDiv = true := by
      cases hb : m.body.hasDiv
      · have := body_run_noDiv m.body x hb
        simp only [Model.run] at h
        rw [h] at this
        cases this
      · rfl
    simp [readback, Res.status, Res.word, Decl.Admits, Model.decl, Decl.expected, hd, firstCase, h]

/-- A failure that a checked evaluation reports comes from a model with a division. -/
theorem hasDiv_of_error {m : Model} {x : List W} {p : W} (h : m.run x = .error p) :
    m.body.hasDiv = true := by
  cases hb : m.body.hasDiv
  · have := body_run_noDiv m.body x hb
    simp only [Model.run] at h
    rw [h] at this
    cases this
  · rfl

/-- The declaration admits one outcome at each input: that of the checked evaluation. -/
theorem admits_eq {m : Model} {x : List W} {o : Outcome W W} (h : m.decl.Admits x o) :
    o = readback (m.run x).status (m.run x).word := by
  cases hr : m.run x with
  | ok v =>
    have hv : v = m.denote x := body_run_ok m.body x hr
    cases o with
    | ok w =>
      simp only [Decl.Admits, Model.decl, beq_iff_eq] at h
      simp [readback, Res.status, Res.word, h.2, hv]
    | err n e =>
      simp only [Decl.Admits, Model.decl, Decl.expected] at h
      split at h <;> simp [firstCase, hr, Res.status] at h
  | error p =>
    have hd := hasDiv_of_error hr
    cases o with
    | ok w => simp [Decl.Admits, Model.decl, Decl.expected, hd, firstCase, hr, Res.status] at h
    | err n e =>
      simp [Decl.Admits, Model.decl, Decl.expected, hd, firstCase, hr, Res.status, Res.word] at h
      simp [readback, Res.status, Res.word, h.1, h.2]

/-! ## The two programs -/

/-- `1` where `x` is `0`, `0` elsewhere: `((x - 1) & ~x) >> 31`. -/
def isZero (x : Expr) : Expr := .shr (.and (.sub x (.lit 1)) (.not x)) 31

/-- The divisor `select(x == 0, 1, x)`. -/
def nz (x : Expr) : Expr := .select .eq x (.lit 0) (.lit 1) x

def orF : Option Expr → Option Expr → Option Expr
  | none, g => g
  | some f, none => some f
  | some f, some g => some (.or f g)

def orE : Option Expr → Expr → Expr
  | none, e => e
  | some f, e => .or f e

/-- Where the status `f` is `1`, the payload `v`; elsewhere `rest`. -/
def guard (f : Option Expr) (v rest : Expr) : Expr :=
  match f with
  | none => rest
  | some f => .select .eq f (.lit 1) v rest

abbrev Gen := Option Expr × Expr

def genUn (mk : Expr → Expr) (A : Gen) : Gen := (A.1, guard A.1 A.2 (mk A.2))

def genBin (mk : Expr → Expr → Expr) (A B : Gen) : Gen :=
  (orF A.1 B.1, guard A.1 A.2 (guard B.1 B.2 (mk A.2 B.2)))

def genChk (mk : Expr → Expr → Expr) (A B : Gen) : Gen :=
  (some (orE (orF A.1 B.1) (isZero B.2)),
    guard A.1 A.2 (guard B.1 B.2 (.select .eq B.2 (.lit 0) A.2 (mk A.2 (nz B.2)))))

/-- The status (`none`: it cannot fail) and the value of an expression, as IR expressions. -/
def gen {n : Nat} (names : List String) : Exp n → Gen
  | .var i _ => (none, .var (names.getD i ""))
  | .lit v => (none, .lit v)
  | .xor a b => genBin .xor (gen names a) (gen names b)
  | .and a b => genBin .and (gen names a) (gen names b)
  | .or a b => genBin .or (gen names a) (gen names b)
  | .not a => genUn .not (gen names a)
  | .add a b => genBin .add (gen names a) (gen names b)
  | .sub a b => genBin .sub (gen names a) (gen names b)
  | .mul a b => genBin .mul (gen names a) (gen names b)
  | .div a b => genChk .div (gen names a) (gen names b)
  | .rem a b => genChk .rem (gen names a) (gen names b)
  | .shl a k => genUn (.shl · k) (gen names a)
  | .shr a k => genUn (.shr · k) (gen names a)
  | .rotl a k => genUn (.rotl · k) (gen names a)
  | .shlBy a b => genBin .shlBy (gen names a) (gen names b)
  | .shrBy a b => genBin .shrBy (gen names a) (gen names b)

/-- The status expression, `0` where the expression cannot fail. -/
def Gen.status (g : Gen) : Expr := g.1.getD (.lit 0)

/-- Both expressions of `g` return the status and the word of `r`. -/
def Holds (env : Env) (g : Gen) (r : Res) : Prop :=
  g.status.eval env = some r.status ∧ g.2.eval env = some r.word

theorem isZero_val (x : W) : ((x - 1) &&& ~~~x) >>> 31 = if x = 0 then 1 else 0 := by
  split
  · subst_vars; decide
  · next hx =>
    have hx' : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
    have hlt := x.isLt
    have hand : ((x - 1) &&& ~~~x).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_and]
      by_cases hm : x.toNat < 2 ^ 31
      · have : (x - 1).toNat < 2 ^ 31 := by
          rw [BitVec.toNat_sub]; simp; omega
        exact Nat.lt_of_le_of_lt Nat.and_le_left this
      · have : (~~~x).toNat < 2 ^ 31 := by rw [BitVec.toNat_not]; omega
        exact Nat.lt_of_le_of_lt Nat.and_le_right this
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hand]
    rfl

theorem status_le (r : Res) : r.status = 0 ∨ r.status = 1 := by cases r <;> simp [Res.status]

theorem one_or (s : W) (h : s = 0 ∨ s = 1) : 1 ||| s = 1 := by rcases h with rfl | rfl <;> decide

theorem eval_orF {env : Env} {f g : Option Expr} {s t : W}
    (hf : (f.getD (.lit 0)).eval env = some s) (hg : (g.getD (.lit 0)).eval env = some t) :
    ((orF f g).getD (.lit 0)).eval env = some (s ||| t) := by
  cases f <;> cases g <;> simp_all [orF, Expr.eval] <;> simp [← hf, ← hg]

theorem eval_orE {env : Env} {f : Option Expr} {e : Expr} {s t : W}
    (hf : (f.getD (.lit 0)).eval env = some s) (he : e.eval env = some t) :
    (orE f e).eval env = some (s ||| t) := by
  cases f <;> simp_all [orE, Expr.eval] <;> simp [← hf]

theorem eval_guard {env : Env} {f : Option Expr} {v rest : Expr} {s wv wr : W}
    (hf : (f.getD (.lit 0)).eval env = some s) (hv : v.eval env = some wv)
    (hr : rest.eval env = some wr) :
    (guard f v rest).eval env = some (if s = 1 then wv else wr) := by
  cases f with
  | none => simp only [Option.getD_none, Expr.eval, Option.some.injEq] at hf; subst hf; simp [guard, hr]
  | some f =>
    simp only [Option.getD_some] at hf
    simp [guard, Expr.eval, hf, hv, hr, CmpOp.apply]

theorem holds_un {env : Env} {mk : Expr → Expr} {op : W → W} {A : Gen} {x : Res}
    (hmk : ∀ e w, e.eval env = some w → (mk e).eval env = some (op w)) (hA : Holds env A x) :
    Holds env (genUn mk A) (x.map op) := by
  refine ⟨?_, ?_⟩
  · cases x <;> simpa [genUn, Gen.status, Except.map, Res.status] using hA.1
  · rw [genUn, eval_guard hA.1 hA.2 (hmk _ _ hA.2)]
    cases x <;> simp [Except.map, Res.status, Res.word]

theorem holds_bin {env : Env} {mk : Expr → Expr → Expr} {op : W → W → W} {A B : Gen} {x y : Res}
    (hmk : ∀ e e' w w', e.eval env = some w → e'.eval env = some w' →
      (mk e e').eval env = some (op w w'))
    (hA : Holds env A x) (hB : Holds env B y) : Holds env (genBin mk A B) (bin op x y) := by
  refine ⟨?_, ?_⟩
  · rw [Gen.status, genBin, eval_orF hA.1 hB.1]
    cases x <;> cases y <;> simp [bin, Res.status, bind, Except.bind, pure, Except.pure]
  · rw [genBin, eval_guard hA.1 hA.2 (eval_guard hB.1 hB.2 (hmk _ _ _ _ hA.2 hB.2))]
    cases x <;> cases y <;> simp [bin, Res.status, Res.word, bind, Except.bind, pure, Except.pure]

theorem holds_chk {env : Env} {mk : Expr → Expr → Expr} {op : W → W → W} {A B : Gen} {x y : Res}
    (hmk : ∀ e e' w w', e.eval env = some w → e'.eval env = some w' →
      (mk e e').eval env = some (op w w'))
    (hA : Holds env A x) (hB : Holds env B y) : Holds env (genChk mk A B) (chk op x y) := by
  have hz : (isZero B.2).eval env = some (if y.word = 0 then 1 else 0) := by
    have := isZero_val y.word
    simp only [isZero, Expr.eval, hB.2, Option.bind_some] at *
    exact congrArg some this
  have hnz : (nz B.2).eval env = some (if y.word = 0 then 1 else y.word) := by
    simp [nz, Expr.eval, hB.2, CmpOp.apply]
  refine ⟨?_, ?_⟩
  · simp only [Gen.status, genChk, Option.getD_some]
    rw [eval_orE (eval_orF hA.1 hB.1) hz]
    rcases x with a | a <;> rcases y with b | b <;> by_cases hb : b = 0#32 <;>
      simp [chk, Res.status, Res.word, bind, Except.bind, hb, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure] <;> decide
  · rw [genChk, eval_guard hA.1 hA.2 (eval_guard hB.1 hB.2 (by
      simp [Expr.eval, hA.2, hB.2, hmk _ _ _ _ hA.2 hnz, CmpOp.apply]; rfl))]
    rcases x with a | a <;> rcases y with b | b <;> by_cases hb : b = 0#32 <;>
      simp [chk, Res.status, Res.word, bind, Except.bind, hb, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure]

/-- **The generated expressions.** Wherever the environment binds distinct names to the values
in scope, the status expression returns the status of the checked evaluation and the value
expression its word, for every expression. -/
theorem gen_holds {n : Nat} (names : List String) (ρ : List W) (env : Env)
    (ha : Agrees names ρ env) (hn : names.Nodup) (hl : names.length = n) :
    ∀ e : Exp n, Holds env (gen names e) (e.run ρ)
  | .var i hi => ⟨rfl, by
      simp only [gen, Expr.eval, Exp.run, pure, Except.pure, Res.word]
      exact lookup_agrees names ρ env i ha hn (hl ▸ hi)⟩
  | .lit _ => ⟨rfl, rfl⟩
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b =>
    holds_bin (by intros; simp_all [Expr.eval]) (gen_holds names ρ env ha hn hl a)
      (gen_holds names ρ env ha hn hl b)
  | .shlBy a b =>
    holds_bin (by intros; simp_all [Expr.eval, BitVec.shiftLeft_eq'])
      (gen_holds names ρ env ha hn hl a) (gen_holds names ρ env ha hn hl b)
  | .shrBy a b =>
    holds_bin (by intros; simp_all [Expr.eval, BitVec.ushiftRight_eq'])
      (gen_holds names ρ env ha hn hl a) (gen_holds names ρ env ha hn hl b)
  | .div a b | .rem a b =>
    holds_chk (by intros; simp_all [Expr.eval]) (gen_holds names ρ env ha hn hl a)
      (gen_holds names ρ env ha hn hl b)
  | .not a | .shl a _ | .shr a _ | .rotl a _ =>
    holds_un (by intros; simp_all [Expr.eval]) (gen_holds names ρ env ha hn hl a)

end TypedFailureRequest
