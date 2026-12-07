import WgslReassociation.Comm

/-!
# H4: the controls C1–C8, decided in the kernel

PREREGISTRATION.md, section 5. The inputs of C1, C2 and C5 were found outside the kernel by
`lake exe search` (`Search.lean`, record `records/control-search.json`); C6 and C7 use inputs
fixed in advance. Here they are decided by the kernel (`decide +kernel`, `rfl`), without
`Lean.ofReduceBool`. `fnExposedInlined` (the exposure of a function with its `let`s inlined, section
3.3) is defined here, by the rule of the first hypothesis that uses it (C8).
-/

namespace WgslReassociation

open Evidentc Evidentc.Wgsl

/-- Every `let` variable replaced by its initializer, in parentheses (`m`: innermost first). -/
def inlineExpr (m : List (String × Expr)) : Expr → Expr
  | .var n => match m.lookup n with | some r => .paren r | none => .var n
  | .paren a => .paren (inlineExpr m a)
  | .bin o a b => .bin o (inlineExpr m a) (inlineExpr m b)
  | .neg a => .neg (inlineExpr m a)
  | .f32Of a => .f32Of (inlineExpr m a)
  | .sqrt a => .sqrt (inlineExpr m a)
  | .trunc a => .trunc (inlineExpr m a)
  | .floor a => .floor (inlineExpr m a)
  | .u32Of a => .u32Of (inlineExpr m a)
  | .bitcastF32 a => .bitcastF32 (inlineExpr m a)
  | .select o a b t f =>
    .select o (inlineExpr m a) (inlineExpr m b) (inlineExpr m t) (inlineExpr m f)
  | e => e

/-- The initializers and the result of `f`, with the `let`s inlined. -/
def inlined (f : F32FnDef) : List Expr :=
  let m := f.lets.foldl (fun m p => (p.1, inlineExpr m p.2) :: m) []
  m.reverse.map (·.2) ++ [inlineExpr m f.result]

/-- Exposure when chains pass through `let`s. -/
def fnExposedInlined (f : F32FnDef) : Bool := (inlined f).any exposed

abbrev rne := Binary32.rne

theorem terms_atomic {F : Type} {ops : Binary32Ops F} {env : Env} {fenv : List (String × F)}
    {op : BinOp} {e : Expr} {vs : List F} (ha : atomic e = true) (h : Terms ops env fenv op e vs) :
    ∃ w, vs = [w] ∧ e.evalF32 ops env fenv = some w := by
  cases h with
  | leaf _ h => cases h <;> simp_all [atomic]
  | _ => simp [atomic] at ha

theorem Combines.three {F : Type} {f : F → F → F} (hf : ∀ x y, f x y = f y x) {a b c v : F}
    (h : Combines f [a, b, c] v) :
    ∃ p q r, [a, b, c].Perm [p, q, r] ∧ (v = f p (f q r) ∨ v = f (f p q) r) := by
  cases h with
  | node hp ha hb hca hcb =>
    rename_i as bs _ _
    match as, bs, ha, hb, hp, hca, hcb with
    | [], _, ha, _, _, _, _ => exact absurd rfl ha
    | _, [], _, hb, _, _, _ => exact absurd rfl hb
    | [p], [q, r], _, _, hp, hca, hcb =>
      exact ⟨p, q, r, hp, .inl (by rw [hca.singleton, hcb.pair hf])⟩
    | [p, q], [r], _, _, hp, hca, hcb =>
      exact ⟨p, q, r, hp, .inr (by rw [hca.pair hf, hcb.singleton])⟩
    | [_], [_], _, _, hp, _, _ | [_], _ :: _ :: _ :: _, _, _, hp, _, _
    | [_, _], _ :: _ :: _, _, _, hp, _, _ | _ :: _ :: _ :: _, _ :: _, _, _, hp, _, _ =>
      have := hp.length_eq; (simp at this) <;> omega

/-! C1: the issue's `((r*r)*r)*k`; the tree and the order `(r*(r*k))*r` differ. -/
def e1 : Expr := .bin .mul (.paren (.bin .mul (.paren (.bin .mul (.var "r") (.var "r")))
  (.var "r"))) (.f32Lit 1 1)
def r1 : BitVec 32 := 0x3f974626
def k1 : BitVec 32 := rne.ofDecimal 1 1
theorem c1 : exposed e1 = true ∧
    Admits rne [] [("r", r1)] e1 (rne.mul (rne.mul (rne.mul r1 r1) r1) k1) ∧
    Admits rne [] [("r", r1)] e1 (rne.mul (rne.mul r1 (rne.mul r1 k1)) r1) ∧
    rne.mul (rne.mul (rne.mul r1 r1) r1) k1 ≠ rne.mul (rne.mul r1 (rne.mul r1 k1)) r1 := by
  have hr : Admits rne [] [("r", r1)] (.var "r") r1 := .leaf rfl rfl
  have hk : Admits rne [] [("r", r1)] (.f32Lit 1 1) k1 := .leaf rfl (by decide +kernel)
  refine ⟨rfl, admits_of_evalF32 e1 (by decide +kernel), .chain rfl rfl
    (.bin (.paren (.bin (.paren (.bin (.leaf rfl hr) (.leaf rfl hr))) (.leaf rfl hr)))
      (.leaf rfl hk))
    (.node (as := [r1, r1, k1]) (bs := [r1]) (.cons _ (.cons _ (.swap _ _ _)))
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (.node (as := [r1]) (bs := [r1, k1]) (.refl _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        (.single _) (.node (.refl _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (.single r1)
          (.single k1))) (.single _)), by decide +kernel⟩

/-! C2: `(l + a*k1) + b*k2`, a sum chain of three terms; the tree and `l + (a*k1 + b*k2)`. -/
def e2 : Expr := .bin .add (.paren (.bin .add (.var "l") (.paren (.bin .mul (.var "a")
  (.f32Lit 1 1))))) (.paren (.bin .mul (.var "b") (.f32Lit 3 1)))
def env2 : List (String × BitVec 32) := [("l", 0x3f974626), ("a", 0x3fadbbaf), ("b", 0x3fd75123)]
def ak : BitVec 32 := rne.mul 0x3fadbbaf (rne.ofDecimal 1 1)
def bk : BitVec 32 := rne.mul 0x3fd75123 (rne.ofDecimal 3 1)
theorem c2 : exposed e2 = true ∧ Admits rne [] env2 e2 (rne.add (rne.add 0x3f974626 ak) bk) ∧
    Admits rne [] env2 e2 (rne.add 0x3f974626 (rne.add ak bk)) ∧
    rne.add (rne.add 0x3f974626 ak) bk ≠ rne.add 0x3f974626 (rne.add ak bk) := by
  refine ⟨rfl, admits_of_evalF32 e2 (by decide +kernel), .chain rfl rfl
    (.bin (.paren (.bin (.leaf rfl (.leaf rfl rfl))
      (.paren (.leaf rfl (admits_of_evalF32 _ (v := ak) (by decide +kernel))))))
      (.paren (.leaf rfl (admits_of_evalF32 _ (v := bk) (by decide +kernel)))))
    (.node (as := [_]) (bs := [_, _]) (.refl _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (.single _) (.node (as := [_]) (.refl _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        (.single _) (.single _))), by decide +kernel⟩

/-! C3: two-term products are not exposed; each has exactly the tree's value under `rne`. -/
theorem c3 : exposed (.bin .mul (.var "a") (.var "b")) = false ∧
    exposed (.bin .mul (.var "a") (.f32Lit 20 1)) = false ∧
    ∀ env fenv v, Admits rne env fenv (.bin .mul (.var "a") (.f32Lit 20 1)) v ↔
      (Expr.bin .mul (.var "a") (.f32Lit 20 1)).evalF32 rne env fenv = some v :=
  ⟨rfl, rfl, fun _ _ _ => rne_admits_iff _ rfl⟩

/-! C4: parentheses that form no chain of three terms, and `-`, which is no chain operator. -/
theorem c4 : exposed (.bin .mul (.paren (.bin .add (.var "a") (.var "b")))
      (.paren (.bin .add (.var "c") (.var "d")))) = false ∧
    exposed (.bin .sub (.paren (.bin .sub (.var "a") (.var "b"))) (.var "c")) = false :=
  ⟨rfl, rfl⟩

/-! C5: the rewrite `(a + b) - a ↦ b` observed on lavapipe is outside `Admits`. -/
def e5 : Expr := .bin .sub (.paren (.bin .add (.var "a") (.var "b"))) (.var "a")
def env5 : List (String × BitVec 32) := [("a", 0x3fa4b63a), ("b", 0x3f9a74ab)]
theorem c5 : (∀ v, Admits rne [] env5 e5 v → v = rne.sub (rne.add 0x3fa4b63a 0x3f9a74ab) 0x3fa4b63a) ∧
    rne.sub (rne.add 0x3fa4b63a 0x3f9a74ab) 0x3fa4b63a ≠ 0x3f9a74ab := by
  refine ⟨fun v h => ?_, by decide +kernel⟩
  have h := (rne_admits_iff e5 rfl).mp h
  rw [show e5.evalF32 rne [] env5 = some (rne.sub (rne.add 0x3fa4b63a 0x3f9a74ab) 0x3fa4b63a)
    by decide +kernel] at h
  exact (Option.some.inj h).symm

/-! C6: `(a + b) + c` on `1, 2^-24, 2^-24` admits `1` (the tree) and `1 + 2^-23`. -/
def e6 : Expr := .bin .add (.paren (.bin .add (.var "a") (.var "b"))) (.var "c")
def env6 : List (String × BitVec 32) := [("a", 0x3f800000), ("b", 0x33800000), ("c", 0x33800000)]
theorem c6 : exposed e6 = true ∧ Admits rne [] env6 e6 0x3f800000 ∧ Admits rne [] env6 e6 0x3f800001 := by
  refine ⟨rfl, admits_of_evalF32 e6 (by decide +kernel), ?_⟩
  have h := Admits.chain (ops := rne) (env := []) (fenv := env6) (op := .add) (a := .paren
    (.bin .add (.var "a") (.var "b"))) (b := .var "c") rfl rfl
    (.bin (.paren (.bin (.leaf rfl (.leaf rfl rfl)) (.leaf rfl (.leaf rfl rfl))))
      (.leaf rfl (.leaf rfl rfl)))
    (.node (as := [_]) (bs := [_, _]) (.refl _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (.single _) (.node (as := [_]) (.refl _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        (.single _) (.single _)))
  have e : opOf rne .add 0x3f800000 (opOf rne .add 0x33800000 0x33800000) = 0x3f800001 := by
    decide +kernel
  rwa [e] at h

/-! C7: `(x * 1.0) * 1.0` is exposed, but on these inputs every admitted value is the tree's:
a normal value, two subnormals, both infinities, a NaN with a payload, `-0` and the largest
finite value. Evidence on these inputs only. -/
def e7 : Expr := .bin .mul (.paren (.bin .mul (.var "x") (.f32Lit 10 1))) (.f32Lit 10 1)
def xs7 : List (BitVec 32) :=
  [0x3f974626, 0x00000001, 0x00400000, 0x7f800000, 0xff800000, 0x7fc00001, 0x80000000, 0x7f7fffff]
theorem c7 : exposed e7 = true ∧ ∀ x ∈ xs7, ∀ v, Admits rne [] [("x", x)] e7 v →
    v = rne.mul (rne.mul x (rne.ofDecimal 10 1)) (rne.ofDecimal 10 1) := by
  refine ⟨rfl, fun x hx v h => ?_⟩
  unfold e7 at h
  have hl : Binary32.literalOk 10 1 = true := by decide +kernel
  cases h with
  | leaf ha _ => simp [atomic] at ha
  | chain _ _ ht hc =>
    cases ht with
    | leaf hl _ => simp [isLink] at hl
    | bin ht1 ht2 =>
      cases ht1 with
      | leaf hl _ => simp [isLink] at hl
      | paren ht1 =>
        cases ht1 with
        | leaf hl _ => simp [isLink] at hl
        | bin hx' ho' =>
          obtain ⟨w1, rfl, h1⟩ := terms_atomic rfl hx'
          obtain ⟨w2, rfl, h2⟩ := terms_atomic rfl ho'
          obtain ⟨w3, rfl, h3⟩ := terms_atomic rfl ht2
          simp [Expr.evalF32, hl] at h1 h2 h3
          cases h1; cases h2; cases h3
          obtain ⟨p, q, r, hp, hv⟩ := Combines.three (opOf_comm rne_comm .mul) hc
          have hm := fun y (hy : y ∈ [p, q, r]) => hp.mem_iff.mpr hy
          have mp := hm p (by simp); have mq := hm q (by simp); have mr := hm r (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mp mq mr
          simp only [xs7, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hv with rfl | rfl <;> revert hp <;>
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases mp with rfl | rfl | rfl <;> rcases mq with rfl | rfl | rfl <;>
            rcases mr with rfl | rfl | rfl <;> decide +kernel

/-! C8: a `let` is a barrier for `fnExposed`, not for `fnExposedInlined`; a chain under `sqrt`. -/
def f8 : F32FnDef where
  name := "c8"
  params := [("a", .f32), ("b", .f32), ("c", .f32)]
  body := []
  lets := [("t", .bin .add (.var "a") (.var "b"))]
  result := .bin .add (.var "t") (.var "c")
theorem c8 : fnExposed f8 = false ∧ fnExposedInlined f8 = true ∧
    exposed (.sqrt (.bin .mul (.paren (.bin .mul (.var "a") (.var "b"))) (.var "c"))) = true :=
  ⟨rfl, by decide +kernel, rfl⟩

end WgslReassociation
