import RuntimeMonitor.Contract
import RuntimeMonitor.Outcome
import OverflowPolicy

/-!
# Generated monitors, and their agreement with the modeled predicate

`Contract.toExpr?` translates a contract of the fragment to an expression of the `u32` IR of the
evidentc library whose value is `1` where the contract holds and `0` where it does not
(`Contract.toExpr?_eval`); for a contract outside the fragment it returns nothing
(`Contract.toExpr?_isSome`). Three programs are built from it, each only if the program passes
the check of the IR before lowering (`Ir.Program.checked`, `Ir.ArrayProgram.checked`), so that
the proved lowerings of the library give the Rust and WGSL functions:

* `monitor? sig c`: a function of the named words `sig` (inputs and outputs) that returns the
  verdict. **Agreement** (`monitor?_eval`): on every list of arguments of the right length it
  returns `1` if `c` holds of them and `0` if not; so it returns `1` exactly where the contract
  holds and `0` exactly where it does not (`monitor?_success_iff`, `monitor?_violation_iff`).
* `monitored? params out kernel c`: the kernel `kernel` (an expression of the parameters) with
  the monitor inline. It returns `[y, verdict]` where `y` is the value of the unmonitored
  kernel: **monitoring does not change the result** (`monitored?_eval`).
* `enforced? params out ok kernel c d`: the kernel with enforcement. It returns `[y, 1]` where
  the contract holds and `[d, 0]` where it does not (`enforced?_eval`): the result is replaced.
  With `d = 0` these are the words of a rejected result, `OverflowPolicy.checkedWords`
  (`enforced?_checkedWords`). The IR has no statement that stops, so a trap is represented by
  the second word.

A contract outside the fragment gets no program (`monitor?_none_of_unsupported`,
`monitored?_none_of_unsupported`, `enforced?_none_of_unsupported`), and neither does one that
reads a name it was not given (`monitor?_none_of_unsupported`, `monitored?_none_of_outside_name`,
`enforced?_none_of_outside_name`): the generator refuses and
does not emit a weaker check. A contract of the fragment may also be refused, when the IR check
rejects its expression (`Kernel.lean` has fixed examples).

`observe` is the outcome of one call of a stand-alone monitor (`judge` with the generated
monitor and its value); `observe_success_iff`, `observe_violation_iff`, `observe_unsupported_iff`
and `observe_unchecked_iff` say exactly when each outcome is reported.

`subExpr x y` is `x + ~y + 1`, with the operand that reads a variable first, as the IR check
requires of a sum. The wrapping `-` of the IR is not used: its check needs `x` to read a
variable, and in a contract the variable may be only in `y`.
-/

namespace RuntimeMonitor

open Evidentc Evidentc.Ir
open RefinedValues (Pred NonZero Below)

/-- `1` if `p`, else `0`: the verdict word. -/
def bit (p : Prop) [Decidable p] : BitVec 32 := if p then 1 else 0

theorem bit_eq_one_iff (p : Prop) [Decidable p] : bit p = 1 ↔ p := by
  unfold bit; split <;> simp [*]

theorem bit_eq_zero_iff (p : Prop) [Decidable p] : bit p = 0 ↔ ¬ p := by
  unfold bit; split <;> simp [*]

/-- `bit` of equivalent propositions, whatever their `Decidable` instances: used to replace the
instance of `Atom.Holds` (a `match` on the atom) by the instance of the unfolded proposition,
before `simp` unfolds the proposition (and not the instance) and `split` cannot read the `if`. -/
theorem bit_iff {p q : Prop} {_ : Decidable p} [Decidable q] (h : p ↔ q) : bit p = bit q := by
  unfold bit
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

/-- The IR environment gives every name of `names` the value that `ρ` gives it. -/
def Agree (env : Ir.Env) (ρ : RefinedValues.Env) (names : List String) : Prop :=
  ∀ x ∈ names, (env.lookup x).map (·.2) = some (ρ x)

theorem Agree.left {env : Ir.Env} {ρ : RefinedValues.Env} {l₁ l₂ : List String}
    (h : Agree env ρ (l₁ ++ l₂)) : Agree env ρ l₁ := fun x hx => h x (List.mem_append_left _ hx)

theorem Agree.right {env : Ir.Env} {ρ : RefinedValues.Env} {l₁ l₂ : List String}
    (h : Agree env ρ (l₁ ++ l₂)) : Agree env ρ l₂ := fun x hx => h x (List.mem_append_right _ hx)

def Term.toExpr : Term → Expr
  | .var n => .var n
  | .lit v => .lit v
  | .add a b => .add a.toExpr b.toExpr
  | .mul a b => .mul a.toExpr b.toExpr

theorem Term.toExpr_eval {env : Ir.Env} {ρ : RefinedValues.Env} :
    ∀ (t : Term), Agree env ρ t.names → t.toExpr.eval env = some (t.val ρ)
  | .var n, h => h n List.mem_cons_self
  | .lit _, _ => rfl
  | .add a b, h => by
    simp [Term.toExpr, Expr.eval, Term.val, Term.toExpr_eval a h.left, Term.toExpr_eval b h.right]
  | .mul a b, h => by
    simp [Term.toExpr, Expr.eval, Term.val, Term.toExpr_eval a h.left, Term.toExpr_eval b h.right]

theorem select_eval {env : Ir.Env} {op : CmpOp} {a b t f : Expr} {x y vt vf : BitVec 32}
    (ha : a.eval env = some x) (hb : b.eval env = some y) (ht : t.eval env = some vt)
    (hf : f.eval env = some vf) :
    (Expr.select op a b t f).eval env = some (if op.apply x y then vt else vf) := by
  simp [Expr.eval, ha, hb, ht, hf]

/-- `x - y` as `x + ~y + 1`, the operand that reads a variable first (`Expr.sub` would need `x`
to read one). -/
def subExpr (x y : Expr) : Expr :=
  if x.hasVar then .add (.add x (.not y)) (.lit 1) else .add (.add (.not y) x) (.lit 1)

theorem subExpr_eval {env : Ir.Env} {x y : Expr} {a b : BitVec 32} (hx : x.eval env = some a)
    (hy : y.eval env = some b) : (subExpr x y).eval env = some (a - b) := by
  have e : a + ~~~b + 1#32 = a - b := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  unfold subExpr
  split
  · simp [Expr.eval, hx, hy, e]
  · simp [Expr.eval, hx, hy, BitVec.add_comm (~~~b) a, e]

/-- The verdict expression of an atom of the fragment. -/
def Atom.toExpr? : Atom → Option Expr
  | .le a b => some (.select .lt b.toExpr a.toExpr (.lit 0) (.lit 1))
  | .eq a b => some (.select .eq a.toExpr b.toExpr (.lit 1) (.lit 0))
  | .within a b tol =>
    some (.select .lt (.lit tol)
      (.select .lt a.toExpr b.toExpr (subExpr b.toExpr a.toExpr) (subExpr a.toExpr b.toExpr))
      (.lit 0) (.lit 1))
  | .pred .nonzero a => some (.select .eq a.toExpr (.lit 0) (.lit 0) (.lit 1))
  | .pred (.below n) a =>
    some (if n < 2 ^ 32 then .select .lt a.toExpr (.lit (BitVec.ofNat 32 n)) (.lit 1) (.lit 0)
      else .lit 1)
  | .withinF32 .. => none

theorem Atom.toExpr?_isSome (a : Atom) : a.toExpr?.isSome = a.inFragment := by
  cases a with
  | pred p t => cases p <;> rfl
  | _ => rfl

theorem Atom.toExpr?_eval {env : Ir.Env} {ρ : RefinedValues.Env} {a : Atom} {e : Expr}
    (he : a.toExpr? = some e) (h : Agree env ρ a.names) : e.eval env = some (bit (a.Holds ρ)) := by
  cases a with
  | le a b =>
    cases he
    rw [select_eval (Term.toExpr_eval b h.right) (Term.toExpr_eval a h.left) rfl rfl,
      bit_iff (p := (Atom.le a b).Holds ρ) (q := (a.val ρ).toNat ≤ (b.val ρ).toNat) Iff.rfl]
    simp only [CmpOp.apply, BitVec.ult, bit, decide_eq_true_eq]
    congr 1
    split <;> split <;> first | rfl | omega
  | eq a b =>
    cases he
    rw [select_eval (Term.toExpr_eval a h.left) (Term.toExpr_eval b h.right) rfl rfl,
      bit_iff (p := (Atom.eq a b).Holds ρ) (q := a.val ρ = b.val ρ) Iff.rfl]
    by_cases hab : a.val ρ = b.val ρ <;> simp [CmpOp.apply, bit, hab]
  | within a b tol =>
    cases he
    have ha := Term.toExpr_eval a h.left
    have hb := Term.toExpr_eval b h.right
    rw [select_eval rfl (select_eval ha hb (subExpr_eval hb ha) (subExpr_eval ha hb)) rfl rfl,
      bit_iff (p := (Atom.within a b tol).Holds ρ)
        (q := (a.val ρ).toNat ≤ (b.val ρ).toNat + tol.toNat ∧
          (b.val ρ).toNat ≤ (a.val ρ).toNat + tol.toNat) Iff.rfl]
    simp only [CmpOp.apply, BitVec.ult, bit, decide_eq_true_eq]
    congr 1
    have ha' := (a.val ρ).isLt
    have hb' := (b.val ρ).isLt
    by_cases hlt : (a.val ρ).toNat < (b.val ρ).toNat
    · rw [if_pos hlt, BitVec.toNat_sub_of_le (by show (a.val ρ).toNat ≤ (b.val ρ).toNat; omega)]
      split <;> split <;> first | rfl | omega
    · rw [if_neg hlt, BitVec.toNat_sub_of_le (by show (b.val ρ).toNat ≤ (a.val ρ).toNat; omega)]
      split <;> split <;> first | rfl | omega
  | pred p t =>
    have ht := Term.toExpr_eval t h
    cases p with
    | nonzero =>
      cases he
      rw [select_eval ht rfl rfl rfl,
        bit_iff (p := (Atom.pred .nonzero t).Holds ρ) (q := ¬ t.val ρ = 0) Iff.rfl]
      by_cases hz : t.val ρ = 0 <;> simp [CmpOp.apply, bit, hz]
    | below n =>
      simp only [Atom.toExpr?, Option.some.injEq] at he
      subst he
      split
      · next hn =>
        rw [select_eval ht rfl rfl rfl,
          bit_iff (p := (Atom.pred (.below n) t).Holds ρ) (q := (t.val ρ).toNat < n) Iff.rfl]
        simp only [CmpOp.apply, BitVec.ult, bit, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn]
      · next hn =>
        have := (t.val ρ).isLt
        have hb : Below n (t.val ρ) := by unfold Below; omega
        simp [Expr.eval, bit, Atom.Holds, Pred.holds, hb]
  | withinF32 => cases he

/-- The verdict expression of a contract of the fragment: `and`, `or` and `not` of verdict
words by a `select` on `== 0`. -/
def Contract.toExpr? : Contract → Option Expr
  | .atom a => a.toExpr?
  | .and p q => do
    let ep ← p.toExpr?
    let eq ← q.toExpr?
    pure (.select .eq ep (.lit 0) (.lit 0) eq)
  | .or p q => do
    let ep ← p.toExpr?
    let eq ← q.toExpr?
    pure (.select .eq ep (.lit 0) eq (.lit 1))
  | .not p => do
    let ep ← p.toExpr?
    pure (.select .eq ep (.lit 0) (.lit 1) (.lit 0))

/-- **A verdict expression exists exactly for the contracts of the fragment.** -/
theorem Contract.toExpr?_isSome : ∀ c : Contract, c.toExpr?.isSome = c.inFragment
  | .atom a => a.toExpr?_isSome
  | .and p q | .or p q => by
    have hp := toExpr?_isSome p
    have hq := toExpr?_isSome q
    simp only [Contract.toExpr?, Contract.inFragment]
    cases h1 : p.toExpr? <;> cases h2 : q.toExpr? <;> simp_all
  | .not p => by
    have hp := toExpr?_isSome p
    simp only [Contract.toExpr?, Contract.inFragment]
    cases h1 : p.toExpr? <;> simp_all

/-- **The verdict expression has the value `1` where the contract holds and `0` where it does
not**, in every IR environment that agrees with `ρ` on the names the contract reads. -/
theorem Contract.toExpr?_eval {env : Ir.Env} {ρ : RefinedValues.Env} :
    ∀ {c : Contract} {e : Expr}, c.toExpr? = some e → Agree env ρ c.names →
      e.eval env = some (bit (c.Holds ρ))
  | .atom _, _, he, h => Atom.toExpr?_eval he h
  | .and p q, e, he, h => by
    simp only [Contract.toExpr?] at he
    cases h1 : p.toExpr? with
    | none => simp [h1] at he
    | some ep =>
      cases h2 : q.toExpr? with
      | none => simp [h1, h2] at he
      | some eq =>
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at he
        subst he
        rw [select_eval (toExpr?_eval h1 h.left) rfl rfl (toExpr?_eval h2 h.right)]
        simp only [CmpOp.apply, beq_iff_eq, bit_eq_zero_iff]
        congr 1
        by_cases hp : p.Holds ρ <;> by_cases hq : q.Holds ρ <;> simp [bit, Contract.Holds, hp, hq]
  | .or p q, e, he, h => by
    simp only [Contract.toExpr?] at he
    cases h1 : p.toExpr? with
    | none => simp [h1] at he
    | some ep =>
      cases h2 : q.toExpr? with
      | none => simp [h1, h2] at he
      | some eq =>
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at he
        subst he
        rw [select_eval (toExpr?_eval h1 h.left) rfl (toExpr?_eval h2 h.right) rfl]
        simp only [CmpOp.apply, beq_iff_eq, bit_eq_zero_iff]
        congr 1
        by_cases hp : p.Holds ρ <;> by_cases hq : q.Holds ρ <;> simp [bit, Contract.Holds, hp, hq]
  | .not p, e, he, h => by
    simp only [Contract.toExpr?] at he
    cases h1 : p.toExpr? with
    | none => simp [h1] at he
    | some ep =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at he
      subst he
      rw [select_eval (toExpr?_eval h1 h) rfl rfl rfl]
      simp only [CmpOp.apply, beq_iff_eq, bit_eq_zero_iff]
      congr 1

/-! ## Environments of arguments -/

/-- The named words of a call: each name of `sig` with its argument, and `0` for any other
name. -/
def envOf (sig : List String) (args : List (BitVec 32)) : RefinedValues.Env :=
  fun x => ((sig.zip args).lookup x).getD 0

theorem lookup_paramEnv (x : String) :
    ∀ l : List (String × BitVec 32),
      (Ir.Env.lookup (l.map fun (n, v) => (n, false, v)) x).map (·.2) = l.lookup x
  | [] => rfl
  | (n, v) :: l => by
    simp only [List.map, Ir.Env.lookup, List.lookup]
    by_cases h : n = x
    · subst h; simp
    · have h' : (x == n) = false := by simpa using fun e => h e.symm
      rw [if_neg h, h']
      exact lookup_paramEnv x l

theorem lookup_zip_isSome (x : String) :
    ∀ (sig : List String) (args : List (BitVec 32)), args.length = sig.length → x ∈ sig →
      ((sig.zip args).lookup x).isSome = true
  | [], _, _, h => nomatch h
  | n :: sig, [], hl, _ => by cases hl
  | n :: sig, v :: args, hl, h => by
    simp only [List.zip_cons_cons, List.lookup]
    by_cases hx : x = n
    · subst hx; simp
    · have h' : (x == n) = false := by simpa using hx
      rw [h']
      exact lookup_zip_isSome x sig args (by simpa using hl) (by simpa [hx] using h)

/-- The environment at the start of a program agrees with `envOf` on the parameters. -/
theorem agree_paramEnv {sig : List String} {args : List (BitVec 32)}
    (hl : args.length = sig.length) : Agree (paramEnv sig args) (envOf sig args) sig := by
  intro x hx
  unfold paramEnv envOf
  rw [lookup_paramEnv]
  have := lookup_zip_isSome x sig args hl hx
  cases h : (sig.zip args).lookup x with
  | none => rw [h] at this; cases this
  | some v => rfl

/-! ## The stand-alone monitor -/

/-- The monitor of `c` as a function of the named words `sig`, or nothing: for a contract
outside the fragment, for one that reads a name outside `sig`, for a repeated name, and for an
expression that the IR check rejects. -/
def monitor? (sig : List String) (c : Contract) : Option Program :=
  match c.toExpr? with
  | none => none
  | some e =>
    let p : Program := ⟨sig, [], e⟩
    if c.names.all sig.contains && decide sig.Nodup && p.checked then some p else none

theorem monitor?_spec {sig : List String} {c : Contract} {m : Program}
    (h : monitor? sig c = some m) :
    ∃ e, c.toExpr? = some e ∧ m = ⟨sig, [], e⟩ ∧ (∀ x ∈ c.names, x ∈ sig) ∧ sig.Nodup ∧
      m.checked = true := by
  unfold monitor? at h
  cases he : c.toExpr? with
  | none => simp [he] at h
  | some e =>
    simp only [he] at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hc
      exact ⟨e, rfl, rfl, fun x hx => hc.1.1 x hx, hc.1.2, hc.2⟩
    · cases h

/-- **The generator refuses a contract outside the fragment**: no monitor is returned for a
contract that is not `supported`, so no weaker check stands in for it. -/
theorem monitor?_none_of_unsupported {sig : List String} {c : Contract}
    (h : c.supported sig = false) : monitor? sig c = none := by
  cases hm : monitor? sig c with
  | none => rfl
  | some m =>
    obtain ⟨e, he, -, hn, -, -⟩ := monitor?_spec hm
    have hf : c.inFragment = true := by rw [← Contract.toExpr?_isSome, he]; rfl
    have : c.supported sig = true := by
      simp only [Contract.supported, hf, Bool.true_and, List.all_eq_true, List.contains_iff_mem]
      exact hn
    rw [this] at h; cases h

/-- **Agreement.** A generated monitor returns, on every list of arguments of the length of the
signature, `1` if the contract holds of the named words and `0` if it does not. -/
theorem monitor?_eval {sig : List String} {c : Contract} {m : Program}
    (h : monitor? sig c = some m) {args : List (BitVec 32)} (hl : args.length = sig.length) :
    m.eval args = some (bit (c.Holds (envOf sig args))) := by
  obtain ⟨e, he, rfl, hn, hnd, -⟩ := monitor?_spec h
  simp only [Program.eval, hnd, hl, and_self, if_true, execStmts, Option.bind_eq_bind,
    Option.bind_some]
  exact Contract.toExpr?_eval he (fun x hx => agree_paramEnv hl x (hn x hx))

/-- **A generated monitor returns `1` exactly where the contract holds.** -/
theorem monitor?_success_iff {sig : List String} {c : Contract} {m : Program}
    (h : monitor? sig c = some m) {args : List (BitVec 32)} (hl : args.length = sig.length) :
    m.eval args = some 1 ↔ c.Holds (envOf sig args) := by
  rw [monitor?_eval h hl, Option.some.injEq, bit_eq_one_iff]

/-- **A generated monitor returns `0` exactly where the contract does not hold.** -/
theorem monitor?_violation_iff {sig : List String} {c : Contract} {m : Program}
    (h : monitor? sig c = some m) {args : List (BitVec 32)} (hl : args.length = sig.length) :
    m.eval args = some 0 ↔ ¬ c.Holds (envOf sig args) := by
  rw [monitor?_eval h hl, Option.some.injEq, bit_eq_zero_iff]

/-- A generated monitor has no value on a list of arguments of another length. -/
theorem monitor?_eval_arity {sig : List String} {c : Contract} {m : Program}
    (h : monitor? sig c = some m) {args : List (BitVec 32)} (hl : args.length ≠ sig.length) :
    m.eval args = none := by
  obtain ⟨e, -, rfl, -, -, -⟩ := monitor?_spec h
  simp [Program.eval, hl]

/-- **The Rust and WGSL functions of a generated monitor** return what the monitor returns
(`OverflowPolicy.rust_eval`, `OverflowPolicy.wgsl_eval`), so the same verdict. -/
theorem monitor?_targets {sig : List String} {c : Contract} {m : Program}
    (h : monitor? sig c = some m) (name : String) {args : List (BitVec 32)}
    (hl : args.length = sig.length) :
    (OverflowPolicy.rustOf name m).eval args = some (bit (c.Holds (envOf sig args))) ∧
      (OverflowPolicy.wgslOf name m).eval args = some (bit (c.Holds (envOf sig args))) := by
  obtain ⟨-, -, -, -, -, hc⟩ := monitor?_spec h
  rw [OverflowPolicy.rust_eval name m hc, OverflowPolicy.wgsl_eval name m hc, monitor?_eval h hl]
  exact ⟨rfl, rfl⟩

/-! ## The kernel with the monitor inline, and with enforcement -/

/-- After a declaration of `out` with the value `v`, the IR environment agrees with `ρ` with
`out` set to `v`. -/
theorem agree_decl {env : Ir.Env} {ρ : RefinedValues.Env} {names : List String}
    (h : Agree env ρ names) (out : String) (v : BitVec 32) :
    Agree ((out, true, v) :: env) (ρ.set out v) (out :: names) := by
  intro x hx
  by_cases hxo : x = out
  · subst hxo
    simp [Ir.Env.lookup, RefinedValues.Env.set]
  · have hne : ¬ out = x := fun e => hxo e.symm
    simp only [Ir.Env.lookup, RefinedValues.Env.set, if_neg hne, if_neg hxo]
    exact h x (by simpa [hxo] using hx)

/-- The kernel `kernel`, an expression of `params`, with the monitor of `c` inline: the program
declares `out` as the kernel's value and returns `[out, verdict]`. `c` reads `out` and the
parameters. Nothing is returned for a contract outside the fragment, for a name that is not
`out` or a parameter, for a repeated parameter, and for a program that the IR check rejects. -/
def monitored? (params : List String) (out : String) (kernel : Expr) (c : Contract) :
    Option ArrayProgram :=
  match c.toExpr? with
  | none => none
  | some e =>
    let p : ArrayProgram := ⟨params, [.decl out kernel], [.var out, e]⟩
    if c.names.all (out :: params).contains && decide params.Nodup && p.checked then some p
    else none

theorem monitored?_spec {params : List String} {out : String} {kernel : Expr} {c : Contract}
    {p : ArrayProgram} (h : monitored? params out kernel c = some p) :
    ∃ e, c.toExpr? = some e ∧ p = ⟨params, [.decl out kernel], [.var out, e]⟩ ∧
      (∀ x ∈ c.names, x ∈ out :: params) ∧ params.Nodup ∧ p.checked = true := by
  unfold monitored? at h
  cases he : c.toExpr? with
  | none => simp [he] at h
  | some e =>
    simp only [he] at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hc
      exact ⟨e, rfl, rfl, fun x hx => hc.1.1 x hx, hc.1.2, hc.2⟩
    · cases h

/-- **Monitoring does not change the result.** Where the unmonitored kernel has the value `v`,
the monitored program returns `[v, verdict]`: the first word is the kernel's value on every
argument, whether the contract holds or not, and the second is `1` if the contract holds of the
parameters and the output and `0` if not. -/
theorem monitored?_eval {params : List String} {out : String} {kernel : Expr} {c : Contract}
    {p : ArrayProgram} (h : monitored? params out kernel c = some p) {args : List (BitVec 32)}
    (hl : args.length = params.length) {v : BitVec 32}
    (hk : (⟨params, [], kernel⟩ : Program).eval args = some v) :
    p.eval args = some [v, bit (c.Holds ((envOf params args).set out v))] := by
  obtain ⟨e, he, rfl, hn, hnd, -⟩ := monitored?_spec h
  have hk' : kernel.eval (paramEnv params args) = some v := by
    simpa [Program.eval, hnd, hl, execStmts] using hk
  have hag := agree_decl (agree_paramEnv hl) out v
  have hv := Contract.toExpr?_eval he (fun x hx => hag x (hn x hx))
  simp [ArrayProgram.eval, hnd, hl, execStmts, Ir.Stmt.exec, hk', Expr.eval, Ir.Env.lookup, hv]

/-- The kernel with enforcement: the program returns `[out, 1]` where `c` holds and `[d, 0]`
where it does not. `ok` is the name of the verdict. -/
def enforced? (params : List String) (out ok : String) (kernel : Expr) (c : Contract)
    (d : BitVec 32) : Option ArrayProgram :=
  match c.toExpr? with
  | none => none
  | some e =>
    let p : ArrayProgram := ⟨params, [.decl out kernel, .decl ok e],
      [.select .eq (.var ok) (.lit 0) (.lit d) (.var out), .var ok]⟩
    if c.names.all (out :: params).contains && decide params.Nodup && decide (ok ≠ out) &&
        p.checked then some p
    else none

theorem enforced?_spec {params : List String} {out ok : String} {kernel : Expr} {c : Contract}
    {d : BitVec 32} {p : ArrayProgram} (h : enforced? params out ok kernel c d = some p) :
    ∃ e, c.toExpr? = some e ∧
      p = ⟨params, [.decl out kernel, .decl ok e],
        [.select .eq (.var ok) (.lit 0) (.lit d) (.var out), .var ok]⟩ ∧
      (∀ x ∈ c.names, x ∈ out :: params) ∧ params.Nodup ∧ ok ≠ out ∧ p.checked = true := by
  unfold enforced? at h
  cases he : c.toExpr? with
  | none => simp [he] at h
  | some e =>
    simp only [he] at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hc
      exact ⟨e, rfl, rfl, fun x hx => hc.1.1.1 x hx, hc.1.1.2, hc.1.2, hc.2⟩
    · cases h

/-- **Enforcement replaces the result.** Where the unenforced kernel has the value `v`, the
enforced program returns `[v, 1]` if the contract holds and `[d, 0]` if it does not. -/
theorem enforced?_eval {params : List String} {out ok : String} {kernel : Expr} {c : Contract}
    {d : BitVec 32} {p : ArrayProgram} (h : enforced? params out ok kernel c d = some p)
    {args : List (BitVec 32)} (hl : args.length = params.length) {v : BitVec 32}
    (hk : (⟨params, [], kernel⟩ : Program).eval args = some v) :
    p.eval args =
      some (if c.Holds ((envOf params args).set out v) then [v, 1] else [d, 0]) := by
  obtain ⟨e, he, rfl, hn, hnd, hne, -⟩ := enforced?_spec h
  have hk' : kernel.eval (paramEnv params args) = some v := by
    simpa [Program.eval, hnd, hl, execStmts] using hk
  have hag := agree_decl (agree_paramEnv hl) out v
  have hv := Contract.toExpr?_eval he (fun x hx => hag x (hn x hx))
  by_cases hc : c.Holds ((envOf params args).set out v) <;>
    simp [ArrayProgram.eval, hnd, hl, execStmts, Ir.Stmt.exec, hk', Expr.eval, Ir.Env.lookup, hv,
      hne, CmpOp.apply, bit, hc]

/-- With the default `0`, the enforced program returns the words of a result that is rejected
where the contract does not hold (`OverflowPolicy.checkedWords`). -/
theorem enforced?_checkedWords {params : List String} {out ok : String} {kernel : Expr}
    {c : Contract} {p : ArrayProgram} (h : enforced? params out ok kernel c 0 = some p)
    {args : List (BitVec 32)} (hl : args.length = params.length) {v : BitVec 32}
    (hk : (⟨params, [], kernel⟩ : Program).eval args = some v) :
    p.eval args = some (OverflowPolicy.checkedWords
      (if c.Holds ((envOf params args).set out v) then some v else none)) := by
  rw [enforced?_eval h hl hk]
  split <;> rfl

theorem monitored?_none_of_unsupported {params : List String} {out : String} {kernel : Expr}
    {c : Contract} (h : c.inFragment = false) : monitored? params out kernel c = none := by
  have : c.toExpr? = none := by
    have := Contract.toExpr?_isSome c
    rw [h] at this
    cases hc : c.toExpr? with
    | none => rfl
    | some e => rw [hc] at this; cases this
  simp [monitored?, this]

theorem enforced?_none_of_unsupported {params : List String} {out ok : String} {kernel : Expr}
    {c : Contract} {d : BitVec 32} (h : c.inFragment = false) :
    enforced? params out ok kernel c d = none := by
  have : c.toExpr? = none := by
    have := Contract.toExpr?_isSome c
    rw [h] at this
    cases hc : c.toExpr? with
    | none => rfl
    | some e => rw [hc] at this; cases this
  simp [enforced?, this]

/-- No monitored kernel for a contract that reads a name that is neither the output nor a
parameter. -/
theorem monitored?_none_of_outside_name {params : List String} {out : String} {kernel : Expr}
    {c : Contract} {x : String} (hx : x ∈ c.names) (ho : x ∉ out :: params) :
    monitored? params out kernel c = none := by
  cases h : monitored? params out kernel c with
  | none => rfl
  | some p =>
    obtain ⟨-, -, -, hn, -, -⟩ := monitored?_spec h
    exact absurd (hn x hx) ho

/-- No enforced kernel for a contract that reads a name that is neither the output nor a
parameter. -/
theorem enforced?_none_of_outside_name {params : List String} {out ok : String} {kernel : Expr}
    {c : Contract} {d : BitVec 32} {x : String} (hx : x ∈ c.names) (ho : x ∉ out :: params) :
    enforced? params out ok kernel c d = none := by
  cases h : enforced? params out ok kernel c d with
  | none => rfl
  | some p =>
    obtain ⟨-, -, -, hn, -, -, -⟩ := enforced?_spec h
    exact absurd (hn x hx) ho

/-! ## Outcomes of a stand-alone monitor -/

/-- The verdict in a returned word: `1` holds, `0` does not, anything else is no verdict. -/
def decode : Option (BitVec 32) → Option Bool
  | some v => if v = 1 then some true else if v = 0 then some false else none
  | none => none

/-- The outcome of one call: the monitor generated for `c` (if any) on the words `args`, when
the policy says `on`. -/
def observe (sig : List String) (c : Contract) (on : Bool) (args : List (BitVec 32)) : Outcome :=
  judge (monitor? sig c) (fun m => decode (m.eval args)) on

theorem decode_monitor {sig : List String} {c : Contract} {m : Program}
    (h : monitor? sig c = some m) (args : List (BitVec 32)) :
    decode (m.eval args) =
      if args.length = sig.length then some (decide (c.Holds (envOf sig args))) else none := by
  split
  · next hl =>
    rw [monitor?_eval h hl]
    by_cases hc : c.Holds (envOf sig args) <;> simp [decode, bit, hc]
  · next hl => rw [monitor?_eval_arity h hl]; rfl

/-- **`success` is reported exactly when** a monitor was generated, the policy asked for the
call, the arguments are those of the signature and the contract holds of them. -/
theorem observe_success_iff (sig : List String) (c : Contract) (on : Bool)
    (args : List (BitVec 32)) :
    observe sig c on args = .success ↔
      (monitor? sig c).isSome = true ∧ on = true ∧ args.length = sig.length ∧
        c.Holds (envOf sig args) := by
  unfold observe
  rw [judge_success_iff]
  constructor
  · rintro ⟨m, hm, hon, hr⟩
    rw [decode_monitor hm] at hr
    split at hr
    · next hl => exact ⟨by rw [hm]; rfl, hon, hl, by simpa using hr⟩
    · cases hr
  · rintro ⟨hs, hon, hl, hc⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨m, hm, hon, by rw [decode_monitor hm, if_pos hl]; simp [hc]⟩

/-- **`violation` is reported exactly when** a monitor was generated, the policy asked for the
call, the arguments are those of the signature and the contract does not hold of them. -/
theorem observe_violation_iff (sig : List String) (c : Contract) (on : Bool)
    (args : List (BitVec 32)) :
    observe sig c on args = .violation ↔
      (monitor? sig c).isSome = true ∧ on = true ∧ args.length = sig.length ∧
        ¬ c.Holds (envOf sig args) := by
  unfold observe
  rw [judge_violation_iff]
  constructor
  · rintro ⟨m, hm, hon, hr⟩
    rw [decode_monitor hm] at hr
    split at hr
    · next hl => exact ⟨by rw [hm]; rfl, hon, hl, by simpa using hr⟩
    · cases hr
  · rintro ⟨hs, hon, hl, hc⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨m, hm, hon, by rw [decode_monitor hm, if_pos hl]; simp [hc]⟩

/-- **`unsupported` is reported exactly when no monitor was generated.** -/
theorem observe_unsupported_iff (sig : List String) (c : Contract) (on : Bool)
    (args : List (BitVec 32)) : observe sig c on args = .unsupported ↔ monitor? sig c = none :=
  judge_unsupported_iff

/-- **`unchecked` is reported exactly when** a monitor was generated and either the policy did
not ask for the call or the arguments are not those of the signature. -/
theorem observe_unchecked_iff (sig : List String) (c : Contract) (on : Bool)
    (args : List (BitVec 32)) :
    observe sig c on args = .unchecked ↔
      (monitor? sig c).isSome = true ∧ (on = false ∨ args.length ≠ sig.length) := by
  unfold observe
  rw [judge_unchecked_iff]
  constructor
  · rintro ⟨m, hm, hr⟩
    refine ⟨by rw [hm]; rfl, hr.imp id fun hr => ?_⟩
    rw [decode_monitor hm] at hr
    split at hr
    · cases hr
    · assumption
  · rintro ⟨hs, hr⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨m, hm, hr.imp id fun hl => by rw [decode_monitor hm, if_neg hl]⟩

/-- **The policy-off path is `unchecked`**, for every contract with a monitor and every
arguments, also where the contract holds: a call that was not checked is not a `success`. -/
theorem observe_off {sig : List String} {c : Contract} (h : (monitor? sig c).isSome = true)
    (args : List (BitVec 32)) : observe sig c false args = .unchecked :=
  (observe_unchecked_iff sig c false args).2 ⟨h, Or.inl rfl⟩

/-- A contract outside the fragment is `unsupported` on every call, under every policy. -/
theorem observe_unsupported {sig : List String} {c : Contract} (h : c.supported sig = false)
    (on : Bool) (args : List (BitVec 32)) : observe sig c on args = .unsupported :=
  (observe_unsupported_iff sig c on args).2 (monitor?_none_of_unsupported h)

end RuntimeMonitor
