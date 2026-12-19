import F2.Bad

/-!
# Mechanism N: binding by names (the #766 `Subst` and `select`, copied)

`Subst.src` and `Subst.relation` are strings; `select` matches `(src, dst.name, need.name)`.
Nothing relates the string `relation` to a theorem, or `src` to the model constant.
-/

namespace F2.N

open F2

/-- (#766, copied) A declared substitution. `src` and `relation` are unchecked strings. -/
structure Subst (α β ε : Type) where
  src : String
  need : Need α β
  dst : Realization α β ε
  relation : String
  sound : dst.Sound
  compatible : Compatible need dst

/-- (#766, copied, diagnostics reduced to the refusal kind) The first entry whose three names
match, or the refusal `undeclared` (`capability`). -/
def select {α β ε : Type} (table : List (Subst α β ε)) (src dst need : String) :
    Except RefusalKind (Subst α β ε) :=
  match table.find? (fun s => s.src == src && s.dst.name == dst && s.need.name == need) with
  | some s => .ok s
  | none => .error .capability

def table : List (Subst Nat Nat Unit) :=
  [{ src := "scale", need := needNoOverflow9, dst := u32, relation := "F2.u32_rel",
     sound := u32_sound, compatible := u32_compatible_noOverflow9 },
   { src := "scale", need := needSmall12, dst := fixed, relation := "F2.fixed_rel",
     sound := fixed_sound, compatible := fixed_compatible_small12 },
   { src := "scale", need := needAll9Overflow, dst := u32Checked, relation := "F2.u32Checked_rel",
     sound := u32Checked_sound, compatible := u32Checked_compatible_all9Overflow }]

/-- The name of the selected realization, or `none` when refused. -/
def chosen (r : Except RefusalKind (Subst Nat Nat Unit)) : Option String :=
  match r with
  | .ok s => some s.dst.name
  | .error _ => none

/-- The plan line of N: three strings. -/
def plan := select table "scale" "u32" "no-overflow/0.9"

theorem plan_selects_u32 : chosen plan = some "u32" := by decide

/-! ## c1 (R-13): the consumer's need is `Alt.needNoOverflow9` (same name string, other content).
N accepts: it returns the entry declared for `F2.needNoOverflow9`, which does not cover the
consumer's input `613566757`. -/

theorem c1_accepted :
    chosen (select table "scale" "u32" Alt.needNoOverflow9.name) = some "u32" ∧
      (match select table "scale" "u32" Alt.needNoOverflow9.name with
       | .ok s => s.need.req.space 613566757 != Alt.needNoOverflow9.req.space 613566757
       | .error _ => false) = true := by decide

/-! ## c2 (R-12): the relation string names the theorem of a different model (`half_rel`). -/

def tableC2 : List (Subst Nat Nat Unit) :=
  { src := "scale", need := needNoOverflow9, dst := u32, relation := "F2.half_rel",
    sound := u32_sound, compatible := u32_compatible_noOverflow9 } :: table.tail

theorem c2_accepted : chosen (select tableC2 "scale" "u32" "no-overflow/0.9") = some "u32" := by decide

/-- c2, second form: the source string names a model that is not `scale`; the entry is
`half`'s realization registered under the source `"scale"`. Accepted. -/
def tableC2b : List (Subst Nat Nat Unit) :=
  [{ src := "scale", need := ⟨"every", ⟨fun _ => true, [], true⟩, fun _ _ => true, .proven⟩,
     dst := halfR, relation := "F2.half_rel", sound := ⟨fun _ _ _ _ h => by simp [halfR] at h,
       fun x _ v h => by simp only [halfR, Evidentc.Outcomes.Outcome.ok.injEq] at h; subst h
                         simp [halfR, Evidentc.Outcomes.Decl.expected, Evidentc.Outcomes.firstCase,
                           half, Nat.shiftRight_eq_div_pow]⟩,
     compatible := ⟨fun _ _ => rfl, fun _ _ _ h => by simp [halfR, Evidentc.Outcomes.firstCase] at h,
       fun _ _ _ _ _ => rfl, by decide⟩ }]

theorem c2b_accepted : chosen (select tableC2b "scale" "half" "every") = some "half" := by decide

/-! ## c3: the relation string names the theorem about the copy `scaleCopy`. Accepted. -/

def tableC3 : List (Subst Nat Nat Unit) :=
  { src := "scale", need := needNoOverflow9, dst := u32, relation := "F2.u32_rel_copy",
    sound := u32_sound, compatible := u32_compatible_noOverflow9 } :: table.tail

theorem c3_accepted : chosen (select tableC3 "scale" "u32" "no-overflow/0.9") = some "u32" := by decide

/-! ## c6: overlap. `u32Checked` also meets `needNoOverflow9`; with both entries in the table the
consumer's three strings choose; the other candidate is not reported. With the same three
strings twice, `find?` silently returns the first. -/

def tableC6 : List (Subst Nat Nat Unit) :=
  table ++
  [{ src := "scale", need := needNoOverflow9, dst := u32Checked,
     relation := "F2.u32Checked_rel", sound := u32Checked_sound,
     compatible := u32Checked_compatible_noOverflow9 }]

theorem c6_explicit : chosen (select tableC6 "scale" "u32" "no-overflow/0.9") = some "u32" ∧
    chosen (select tableC6 "scale" "u32Checked" "no-overflow/0.9") = some "u32Checked" := by decide

/-- `u32Checked` under the name `"u32"`. -/
def u32CheckedAsU32 : Realization Nat Nat Unit := { u32Checked with name := "u32" }

/-- c6, duplicate key: two entries named `"u32"` for the same need (the second is `u32Checked`
renamed); the first in list order wins, without a diagnostic. -/
def tableDup : List (Subst Nat Nat Unit) :=
  table ++
  [{ src := "scale", need := needNoOverflow9, dst := u32CheckedAsU32,
     relation := "F2.u32Checked_rel", sound := ⟨u32Checked_sound.1, u32Checked_sound.2⟩,
     compatible := ⟨u32Checked_compatible_noOverflow9.1, u32Checked_compatible_noOverflow9.2,
       u32Checked_compatible_noOverflow9.3, u32Checked_compatible_noOverflow9.4⟩ }]

theorem c6_dup_first_wins :
    (match select tableDup "scale" "u32" "no-overflow/0.9" with
     | .ok s => s.dst.decl.failures.length | .error _ => 99) = 0 ∧
    (match select (tableDup.reverse) "scale" "u32" "no-overflow/0.9" with
     | .ok s => s.dst.decl.failures.length | .error _ => 99) = 1 := by decide

end F2.N

namespace F2.N
open F2

/-! ## c7: the relation string names a theorem closed by `sorry` / an axiom. The table does not
refer to the theorem, so it is accepted with no warning and its axioms are unchanged. -/

def fixedAx : Realization Nat Nat Unit := { fixed with name := "fixedAx" }

def tableC7 : List (Subst Nat Nat Unit) :=
  [{ src := "scale", need := needSmall12, dst := fixed, relation := "F2.fixed_rel_sorry",
     sound := fixed_sound, compatible := fixed_compatible_small12 },
   { src := "scale", need := needSmall12, dst := fixedAx,
     relation := "F2.fixed_rel_axiom", sound := ⟨fixed_sound.1, fixed_sound.2⟩,
     compatible := ⟨fixed_compatible_small12.1, fixed_compatible_small12.2,
       fixed_compatible_small12.3, fixed_compatible_small12.4⟩ }]

theorem c7_accepted : chosen (select tableC7 "scale" "fixed" "small/1.2") = some "fixed" ∧
    chosen (select tableC7 "scale" "fixedAx" "small/1.2") = some "fixedAx" := by decide

end F2.N
