import Mathlib.Tactic

/-!
# Deriving an explicit formula from a relation

The model author writes only the relation `β * λ ^ 4 = k` and the domain `0 < λ`
(λ in µm, β in 1/km). A single rewrite rule turns `x * c = r` into `x = r / c`
and emits the side condition `c ≠ 0`. We prove the rule sound under that side
condition, discharge it for the sky model from `0 < λ`, and show that the
equivalence fails once the condition is dropped.
-/

namespace DeriveRayleigh

/-- Variables of the sky model. -/
inductive Var where
  | beta
  | lam
  | k
  deriving DecidableEq, Repr

/-- Deeply embedded real-valued expressions. -/
inductive Expr where
  | var (v : Var)
  | mul (a b : Expr)
  | div (a b : Expr)
  | pow (a : Expr) (n : ℕ)
  deriving Repr

/-- Real semantics. Division follows Lean's convention `x / 0 = 0`. -/
noncomputable def Expr.eval (ρ : Var → ℝ) : Expr → ℝ
  | .var v => ρ v
  | .mul a b => a.eval ρ * b.eval ρ
  | .div a b => a.eval ρ / b.eval ρ
  | .pow a n => a.eval ρ ^ n

/-- A relation `lhs = rhs` written by the model author. -/
structure Rel where
  lhs : Expr
  rhs : Expr

def Rel.Holds (r : Rel) (ρ : Var → ℝ) : Prop := r.lhs.eval ρ = r.rhs.eval ρ

/-- An explicit formula for `target`, valid when `nonzero` does not vanish. -/
structure Solution where
  target : Var
  value : Expr
  nonzero : Expr
  deriving Repr

/-- The only solving rule in this experiment: `x * c = r` gives `x = r / c` if `c ≠ 0`. -/
def solveMul (x : Var) (r : Rel) : Option Solution :=
  match r.lhs with
  | .mul (.var y) c => if y = x then some ⟨x, .div r.rhs c, c⟩ else none
  | _ => none

/-- Soundness of the rule: under its side condition, the relation and the formula agree. -/
theorem solveMul_sound {x : Var} {r : Rel} {s : Solution}
    (h : solveMul x r = some s) (ρ : Var → ℝ) (hc : s.nonzero.eval ρ ≠ 0) :
    r.Holds ρ ↔ ρ s.target = s.value.eval ρ := by
  obtain ⟨lhs, rhs⟩ := r
  rcases lhs with _ | ⟨a, c⟩ | _ | _ <;> try simp [solveMul] at h
  rcases a with ⟨y⟩ | _ | _ | _ <;> try simp [solveMul] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Rel.Holds, Expr.eval] at hc ⊢
  exact (eq_div_iff hc).symm

/-! ## The sky model -/

/-- `β * λ ^ 4 = k`: what the author writes. No solving steps, no evaluation order. -/
def skyRel : Rel := ⟨.mul (.var .beta) (.pow (.var .lam) 4), .var .k⟩

def skySolution : Solution :=
  ⟨.beta, .div (.var .k) (.pow (.var .lam) 4), .pow (.var .lam) 4⟩

/-- The rule derives `β = k / λ ^ 4` with side condition `λ ^ 4 ≠ 0`. -/
theorem sky_solve : solveMul .beta skyRel = some skySolution := by
  simp [solveMul, skyRel, skySolution]

/-- The author's domain `0 < λ` discharges the side condition. -/
theorem sky_nonzero (ρ : Var → ℝ) (hlam : 0 < ρ .lam) : skySolution.nonzero.eval ρ ≠ 0 := by
  simp only [skySolution, Expr.eval]
  exact pow_ne_zero 4 hlam.ne'

/-- Claim `real_model_equivalence`: on the domain, the relation and the derived formula agree. -/
theorem sky_equiv (ρ : Var → ℝ) (hlam : 0 < ρ .lam) :
    skyRel.Holds ρ ↔ ρ .beta = ρ .k / ρ .lam ^ 4 := by
  have := solveMul_sound sky_solve ρ (sky_nonzero ρ hlam)
  simpa [skySolution, Expr.eval] using this

/-- Control: without the side condition the equivalence is false (λ = 0, k = 0, β = 1). -/
theorem sky_equiv_needs_condition :
    ¬ ∀ ρ : Var → ℝ, skyRel.Holds ρ ↔ ρ .beta = ρ .k / ρ .lam ^ 4 := by
  intro h
  let ρ : Var → ℝ := fun
    | .beta => 1
    | .lam => 0
    | .k => 0
  have h1 : skyRel.Holds ρ := by simp [Rel.Holds, skyRel, Expr.eval, ρ]
  have h2 := (h ρ).1 h1
  simp [ρ] at h2

end DeriveRayleigh
