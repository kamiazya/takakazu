import Evidentc.Outcomes.StatusValue

/-!
# Candidate: checked `u32` division and addition as status/value programs

**Candidate fragment under research. This module declares no guarantee of the Rust or WGSL
backend**; see `Evidentc.Outcomes.StatusValue` and `StatusValue/RESEARCH.md`.

Three declarations of `Evidentc.Outcomes`, each with the `Ir.ArrayProgram` that realizes it as
`[status, value]`:

* `divDecl`, `divProg`: `a / b` on `u32`, with the failure `zeroDivisor` (kind
  `mathematical`, payload `0`) where `b = 0`. The program computes the quotient on the
  substituted divisor `select(b == 0, 1, b)`, the guard that `Ir.Expr.nonZero` accepts, so the
  division is never by zero, in the IR or in a target.
* `addDecl`, `addProg`: `a + b` on `u32`, with the failure `overflow` (kind `realization`,
  payload the low 32 bits of the sum) where `a + b ≥ 2^32` on natural numbers. The program
  uses the carry test `a + b < a` of the wrapping sum; `carry_iff` relates the two.
* `sumDivDecl`, `sumDivProg`: `(a + b) / c`, with `zeroDivisor` where `c = 0` before
  `overflow` where `a + b ≥ 2^32`. The two overlap, so the order of precedence is observable;
  this declaration exists for the precedence control (`StatusValue/Controls.lean`).

For each: `*_checked` (the program passes `ArrayProgram.checked`, decided by the kernel),
`*_realizes` (`Realizes`: it decodes on every input and the outcome function it realizes is
`Certified`), `*_rust` and `*_wgsl` (the lowered functions are `Certified` realizations too),
and non-vacuity examples on the lowered functions (`*_rust_ok`, `*_rust_err`, ...), decided by
the kernel.
-/

namespace Evidentc.Outcomes.StatusValue

open Evidentc Evidentc.Outcomes

/-- Two arguments. -/
def enc2 (x : BitVec 32 × BitVec 32) : List (BitVec 32) := [x.1, x.2]

/-- Three arguments. -/
def enc3 (x : BitVec 32 × BitVec 32 × BitVec 32) : List (BitVec 32) := [x.1, x.2.1, x.2.2]

/-- `select(b == 0, t, f)` -/
def ifZero (b t f : Ir.Expr) : Ir.Expr := .select .eq b (.lit 0) t f

/-- The divisor `b` substituted by `1` where it is `0`: `select(b == 0, 1, b)`. -/
def guarded (b : Ir.Expr) : Ir.Expr := ifZero b (.lit 1) b

/-! ## Division -/

def divReq : Requirement (BitVec 32 × BitVec 32) where
  space _ := true
  failures := [("zeroDivisor", .mathematical)]
  successRequired := true

/-- The divisor is zero: no quotient exists. -/
def zeroDivisor : FailureCase (BitVec 32 × BitVec 32) (BitVec 32) where
  name := "zeroDivisor"
  kind := .mathematical
  applies x := x.2 == 0
  payload _ := 0
  witness := (7, 0)

def divDecl : Decl (BitVec 32 × BitVec 32) (BitVec 32) (BitVec 32) where
  space _ := true
  failures := [zeroDivisor]
  success x v := x.2 != 0 && v == x.1 / x.2
  successWitness := some ((7, 2), 3)

/-- `[select(b == 0, 1, 0), select(b == 0, 0, a / select(b == 0, 1, b))]` -/
def divProg : Ir.ArrayProgram where
  params := ["a", "b"]
  body := []
  results := [ifZero (.var "b") (.lit 1) (.lit 0),
    ifZero (.var "b") (.lit 0) (.div (.var "a") (guarded (.var "b")))]

theorem div_checked : divProg.checked = true := by decide +kernel

theorem div_eval (a b : BitVec 32) :
    divProg.eval [a, b] = some [if b = 0 then 1 else 0, if b = 0 then 0 else a / b] := by
  by_cases hb : b = 0 <;>
    simp [divProg, ifZero, guarded, Ir.ArrayProgram.eval, Ir.paramEnv, Ir.execStmts,
      Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply, hb] <;> simp_all

theorem div_decodeRun (x : BitVec 32 × BitVec 32) :
    decodeRun (names divDecl) divProg.eval enc2 x =
      some (if x.2 = 0 then .err "zeroDivisor" 0 else .ok (x.1 / x.2)) := by
  obtain ⟨a, b⟩ := x
  by_cases hb : b = 0
  · subst hb; simp [decodeRun, enc2, div_eval, decode, names, divDecl, zeroDivisor]
  · simp only [decodeRun, enc2, div_eval, hb, ite_false, Option.bind_some]
    simp [decode]

theorem div_realizes : Realizes divReq divDecl divProg enc2 := by
  refine ⟨fun x _ => by simp [div_decodeRun], ⟨satisfies_of_check _ _ _ (by decide) ?_, ?_⟩⟩
  · rintro ⟨a, b⟩
    by_cases hb : b = 0
    · subst hb; simp only [checkAt, realized, div_decodeRun]
      simp [divReq, divDecl, Decl.expected, firstCase, zeroDivisor]
    · simp only [checkAt, realized, div_decodeRun]
      simp [divReq, divDecl, Decl.expected, firstCase, zeroDivisor]
      simp_all
  · rintro ⟨a, b⟩ _ he v
    by_cases hb : b = 0
    · subst hb; simp [divDecl]
    · exfalso; apply he; simp [Decl.expected, divDecl, firstCase, zeroDivisor]; simp_all

theorem div_rust (name : String) :
    Certified divReq divDecl (realized divDecl (divProg.toRust name).eval enc2) :=
  (div_realizes.rust name div_checked).2

theorem div_wgsl (name : String) :
    Certified divReq divDecl (realized divDecl (divProg.toWgsl name).eval enc2) :=
  (div_realizes.wgsl name div_checked).2

/-- On every input, the decoded result of the lowered Rust function is the declared outcome. -/
theorem div_rust_eq (name : String) (x : BitVec 32 × BitVec 32) :
    decodeRun (names divDecl) (divProg.toRust name).eval enc2 x =
      some (if x.2 = 0 then .err "zeroDivisor" 0 else .ok (x.1 / x.2)) := by
  rw [decodeRun_rust name div_checked, div_decodeRun]

/-- On every input, the decoded result of the lowered WGSL function is the declared outcome. -/
theorem div_wgsl_eq (name : String) (x : BitVec 32 × BitVec 32) :
    decodeRun (names divDecl) (divProg.toWgsl name).eval enc2 x =
      some (if x.2 = 0 then .err "zeroDivisor" 0 else .ok (x.1 / x.2)) := by
  rw [decodeRun_wgsl name div_checked, div_decodeRun]

theorem div_rust_ok : decodeRun (names divDecl) (divProg.toRust "div_checked").eval enc2 (7, 2) =
    some (.ok 3) := by decide +kernel

theorem div_rust_err : decodeRun (names divDecl) (divProg.toRust "div_checked").eval enc2 (7, 0) =
    some (.err "zeroDivisor" 0) := by decide +kernel

theorem div_wgsl_ok : decodeRun (names divDecl) (divProg.toWgsl "div_checked").eval enc2 (7, 2) =
    some (.ok 3) := by decide +kernel

theorem div_wgsl_err : decodeRun (names divDecl) (divProg.toWgsl "div_checked").eval enc2 (7, 0) =
    some (.err "zeroDivisor" 0) := by decide +kernel

/-! ## Addition -/

/-- The carry test of the wrapping sum decides overflow on natural numbers. -/
theorem carry_iff (a b : BitVec 32) : (a + b).ult a = true ↔ 2 ^ 32 ≤ a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  omega

def addReq : Requirement (BitVec 32 × BitVec 32) where
  space _ := true
  failures := [("overflow", .realization)]
  successRequired := true

/-- The sum is not representable in 32 bits; the payload is its low 32 bits. -/
def overflow : FailureCase (BitVec 32 × BitVec 32) (BitVec 32) where
  name := "overflow"
  kind := .realization
  applies x := decide (2 ^ 32 ≤ x.1.toNat + x.2.toNat)
  payload x := x.1 + x.2
  witness := (0xFFFFFFFF, 1)

def addDecl : Decl (BitVec 32 × BitVec 32) (BitVec 32) (BitVec 32) where
  space _ := true
  failures := [overflow]
  success x v := decide (x.1.toNat + x.2.toNat < 2 ^ 32) && v == x.1 + x.2
  successWitness := some ((1, 2), 3)

/-- `[select(a + b < a, 1, 0), a + b]` -/
def addProg : Ir.ArrayProgram where
  params := ["a", "b"]
  body := []
  results := [.select .lt (.add (.var "a") (.var "b")) (.var "a") (.lit 1) (.lit 0),
    .add (.var "a") (.var "b")]

theorem add_checked : addProg.checked = true := by decide +kernel

theorem add_eval (a b : BitVec 32) :
    addProg.eval [a, b] = some [if (a + b).ult a then 1 else 0, a + b] := by
  simp [addProg, Ir.ArrayProgram.eval, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup,
    Ir.CmpOp.apply]
  rfl

theorem add_decodeRun (x : BitVec 32 × BitVec 32) :
    decodeRun (names addDecl) addProg.eval enc2 x =
      some (if 2 ^ 32 ≤ x.1.toNat + x.2.toNat then .err "overflow" (x.1 + x.2)
        else .ok (x.1 + x.2)) := by
  obtain ⟨a, b⟩ := x
  by_cases hc : 2 ^ 32 ≤ a.toNat + b.toNat
  · have h := (carry_iff a b).2 hc
    simp only [decodeRun, enc2, add_eval, h, ite_true, Option.bind_some, hc]
    simp [decode, names, addDecl, overflow]
  · have h : (a + b).ult a = false := by
      cases h' : (a + b).ult a
      · rfl
      · exact absurd ((carry_iff a b).1 h') hc
    simp only [decodeRun, enc2, add_eval, h, hc, ite_false, Option.bind_some]
    simp [decode]

theorem add_realizes : Realizes addReq addDecl addProg enc2 := by
  refine ⟨fun x _ => by simp [add_decodeRun], ⟨satisfies_of_check _ _ _ (by decide) ?_, ?_⟩⟩
  · rintro ⟨a, b⟩
    by_cases hc : 2 ^ 32 ≤ a.toNat + b.toNat
    · simp only [checkAt, realized, add_decodeRun]
      simp [addReq, addDecl, Decl.expected, firstCase, overflow, hc]
    · simp only [checkAt, realized, add_decodeRun]
      simp [addReq, addDecl, Decl.expected, firstCase, overflow, hc]
      omega
  · rintro ⟨a, b⟩ _ he v
    by_cases hc : 2 ^ 32 ≤ a.toNat + b.toNat
    · simp [addDecl]; omega
    · exfalso; apply he; simp [Decl.expected, addDecl, firstCase, overflow]; omega

theorem add_rust (name : String) :
    Certified addReq addDecl (realized addDecl (addProg.toRust name).eval enc2) :=
  (add_realizes.rust name add_checked).2

theorem add_wgsl (name : String) :
    Certified addReq addDecl (realized addDecl (addProg.toWgsl name).eval enc2) :=
  (add_realizes.wgsl name add_checked).2

theorem add_rust_eq (name : String) (x : BitVec 32 × BitVec 32) :
    decodeRun (names addDecl) (addProg.toRust name).eval enc2 x =
      some (if 2 ^ 32 ≤ x.1.toNat + x.2.toNat then .err "overflow" (x.1 + x.2)
        else .ok (x.1 + x.2)) := by
  rw [decodeRun_rust name add_checked, add_decodeRun]

theorem add_wgsl_eq (name : String) (x : BitVec 32 × BitVec 32) :
    decodeRun (names addDecl) (addProg.toWgsl name).eval enc2 x =
      some (if 2 ^ 32 ≤ x.1.toNat + x.2.toNat then .err "overflow" (x.1 + x.2)
        else .ok (x.1 + x.2)) := by
  rw [decodeRun_wgsl name add_checked, add_decodeRun]

theorem add_rust_ok : decodeRun (names addDecl) (addProg.toRust "add_checked").eval enc2 (1, 2) =
    some (.ok 3) := by decide +kernel

theorem add_rust_err :
    decodeRun (names addDecl) (addProg.toRust "add_checked").eval enc2 (0xFFFFFFFF, 1) =
      some (.err "overflow" 0) := by decide +kernel

theorem add_wgsl_ok : decodeRun (names addDecl) (addProg.toWgsl "add_checked").eval enc2 (1, 2) =
    some (.ok 3) := by decide +kernel

theorem add_wgsl_err :
    decodeRun (names addDecl) (addProg.toWgsl "add_checked").eval enc2 (0xFFFFFFFF, 1) =
      some (.err "overflow" 0) := by decide +kernel

/-! ## Division of a sum, with two overlapping failures -/

def sumDivReq : Requirement (BitVec 32 × BitVec 32 × BitVec 32) where
  space _ := true
  failures := [("zeroDivisor", .mathematical), ("overflow", .realization)]
  successRequired := true

/-- The divisor `c` is zero. -/
def zeroDivisor3 : FailureCase (BitVec 32 × BitVec 32 × BitVec 32) (BitVec 32) where
  name := "zeroDivisor"
  kind := .mathematical
  applies x := x.2.2 == 0
  payload _ := 0
  witness := (0xFFFFFFFF, 1, 0)

/-- The sum `a + b` is not representable in 32 bits; the payload is its low 32 bits. -/
def overflow3 : FailureCase (BitVec 32 × BitVec 32 × BitVec 32) (BitVec 32) where
  name := "overflow"
  kind := .realization
  applies x := decide (2 ^ 32 ≤ x.1.toNat + x.2.1.toNat)
  payload x := x.1 + x.2.1
  witness := (0xFFFFFFFF, 1, 1)

/-- `(a + b) / c`: `zeroDivisor` takes precedence over `overflow`. -/
def sumDivDecl : Decl (BitVec 32 × BitVec 32 × BitVec 32) (BitVec 32) (BitVec 32) where
  space _ := true
  failures := [zeroDivisor3, overflow3]
  success x v := x.2.2 != 0 && decide (x.1.toNat + x.2.1.toNat < 2 ^ 32) &&
    v == (x.1 + x.2.1) / x.2.2
  successWitness := some ((3, 4, 7), 1)

/-- `a + b` -/
def sumAB : Ir.Expr := .add (.var "a") (.var "b")

/-- `select(c == 0, 1, select(a + b < a, 2, 0))`, and the value
`select(c == 0, 0, select(a + b < a, a + b, (a + b) / select(c == 0, 1, c)))`. -/
def sumDivProg : Ir.ArrayProgram where
  params := ["a", "b", "c"]
  body := []
  results := [ifZero (.var "c") (.lit 1) (.select .lt sumAB (.var "a") (.lit 2) (.lit 0)),
    ifZero (.var "c") (.lit 0) (.select .lt sumAB (.var "a") sumAB (.div sumAB (guarded (.var "c"))))]

theorem sumDiv_checked : sumDivProg.checked = true := by decide +kernel

/-- The declared outcome of `sumDivDecl`, in closed form. -/
def sumDivOutcome (x : BitVec 32 × BitVec 32 × BitVec 32) : Out :=
  if x.2.2 = 0 then .err "zeroDivisor" 0
  else if 2 ^ 32 ≤ x.1.toNat + x.2.1.toNat then .err "overflow" (x.1 + x.2.1)
  else .ok ((x.1 + x.2.1) / x.2.2)

theorem sumDiv_eval (a b c : BitVec 32) :
    sumDivProg.eval [a, b, c] = some
      [if c = 0 then 1 else if (a + b).ult a then 2 else 0,
       if c = 0 then 0 else if (a + b).ult a then a + b else (a + b) / (if c = 0 then 1 else c)] := by
  simp [sumDivProg, ifZero, guarded, sumAB, Ir.ArrayProgram.eval, Ir.paramEnv, Ir.execStmts,
    Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply]
  exact ⟨rfl, rfl⟩

theorem sumDiv_decodeRun (x : BitVec 32 × BitVec 32 × BitVec 32) :
    decodeRun (names sumDivDecl) sumDivProg.eval enc3 x = some (sumDivOutcome x) := by
  obtain ⟨a, b, c⟩ := x
  by_cases hz : c = 0
  · subst hz
    simp only [decodeRun, enc3, sumDiv_eval, ite_true, Option.bind_some]
    simp [decode, names, sumDivDecl, zeroDivisor3, sumDivOutcome]
  · by_cases hc : 2 ^ 32 ≤ a.toNat + b.toNat
    · have h := (carry_iff a b).2 hc
      simp only [decodeRun, enc3, sumDiv_eval, hz, h, ite_true, ite_false, Option.bind_some]
      simp [decode, names, sumDivDecl, zeroDivisor3, overflow3, sumDivOutcome]
      simp_all
    · have h : (a + b).ult a = false := by
        cases h' : (a + b).ult a
        · rfl
        · exact absurd ((carry_iff a b).1 h') hc
      simp only [decodeRun, enc3, sumDiv_eval, hz, h, ite_false, Option.bind_some]
      simp [decode, sumDivOutcome]
      simp_all

theorem sumDiv_realizes : Realizes sumDivReq sumDivDecl sumDivProg enc3 := by
  refine ⟨fun x _ => by simp [sumDiv_decodeRun], ⟨satisfies_of_check _ _ _ (by decide) ?_, ?_⟩⟩
  · rintro ⟨a, b, c⟩
    simp only [checkAt, realized, sumDiv_decodeRun]
    by_cases hz : c = 0
    · subst hz
      simp [sumDivReq, sumDivDecl, Decl.expected, firstCase, zeroDivisor3, sumDivOutcome]
    · by_cases hc : 2 ^ 32 ≤ a.toNat + b.toNat
      · simp [sumDivReq, sumDivDecl, Decl.expected, firstCase, zeroDivisor3, overflow3,
          sumDivOutcome, hc]
        simp_all
      · simp [sumDivReq, sumDivDecl, Decl.expected, firstCase, zeroDivisor3, overflow3,
          sumDivOutcome, hc]
        simp_all
  · rintro ⟨a, b, c⟩ _ he v
    by_cases hz : c = 0
    · subst hz; simp [sumDivDecl]
    · by_cases hc : 2 ^ 32 ≤ a.toNat + b.toNat
      · simp [sumDivDecl]; omega
      · exfalso; apply he
        simp [Decl.expected, sumDivDecl, firstCase, zeroDivisor3, overflow3]
        simp_all

theorem sumDiv_rust (name : String) :
    Certified sumDivReq sumDivDecl (realized sumDivDecl (sumDivProg.toRust name).eval enc3) :=
  (sumDiv_realizes.rust name sumDiv_checked).2

theorem sumDiv_wgsl (name : String) :
    Certified sumDivReq sumDivDecl (realized sumDivDecl (sumDivProg.toWgsl name).eval enc3) :=
  (sumDiv_realizes.wgsl name sumDiv_checked).2

/-- Where both failures apply, the lowered functions report `zeroDivisor`, the first. -/
theorem sumDiv_rust_both :
    decodeRun (names sumDivDecl) (sumDivProg.toRust "sum_div").eval enc3 (0xFFFFFFFF, 1, 0) =
      some (.err "zeroDivisor" 0) := by decide +kernel

theorem sumDiv_wgsl_both :
    decodeRun (names sumDivDecl) (sumDivProg.toWgsl "sum_div").eval enc3 (0xFFFFFFFF, 1, 0) =
      some (.err "zeroDivisor" 0) := by decide +kernel

theorem sumDiv_rust_overflow :
    decodeRun (names sumDivDecl) (sumDivProg.toRust "sum_div").eval enc3 (0xFFFFFFFF, 2, 1) =
      some (.err "overflow" 1) := by decide +kernel

theorem sumDiv_wgsl_ok :
    decodeRun (names sumDivDecl) (sumDivProg.toWgsl "sum_div").eval enc3 (3, 4, 7) =
      some (.ok 1) := by decide +kernel

theorem sumDiv_rust_ok :
    decodeRun (names sumDivDecl) (sumDivProg.toRust "sum_div").eval enc3 (3, 4, 7) =
      some (.ok 1) := by decide +kernel

theorem sumDiv_wgsl_overflow :
    decodeRun (names sumDivDecl) (sumDivProg.toWgsl "sum_div").eval enc3 (0xFFFFFFFF, 2, 1) =
      some (.err "overflow" 1) := by decide +kernel

/-- On every input, the decoded result of the lowered Rust function is `sumDivOutcome`. -/
theorem sumDiv_rust_eq (name : String) (x : BitVec 32 × BitVec 32 × BitVec 32) :
    decodeRun (names sumDivDecl) (sumDivProg.toRust name).eval enc3 x = some (sumDivOutcome x) := by
  rw [decodeRun_rust name sumDiv_checked, sumDiv_decodeRun]

/-- On every input, the decoded result of the lowered WGSL function is `sumDivOutcome`. -/
theorem sumDiv_wgsl_eq (name : String) (x : BitVec 32 × BitVec 32 × BitVec 32) :
    decodeRun (names sumDivDecl) (sumDivProg.toWgsl name).eval enc3 x = some (sumDivOutcome x) := by
  rw [decodeRun_wgsl name sumDiv_checked, sumDiv_decodeRun]

end Evidentc.Outcomes.StatusValue
