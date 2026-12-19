import LeanNativeFrontend.M3.Choose

/-!
# M3, phase 4b (Q9, Q10): from input bounds to the IR and the Rust AST

For each outcome of `choose`, one theorem says that the returned program, on the encoded inputs
within the bounds, reads back as `sum4` (Q9), and one says the same of the Rust AST that the
existing checked lowering `toRust?` produces from it (Q10). Q10 uses only
`Ir.Program.toRust?_ok_iff`, `Ir.Program.toRust?_eval` and their `ArrayProgram` versions. The
printed text and rustc are not covered (measured in `phase4/run-b.sh`).
-/

namespace LeanNativeFrontend.M3

open LeanNativeFrontend.Models Evidentc

theorem choose_oneWord_inv {w : Bounds} {p : Ir.Program} (hc : choose w = .oneWord p) :
    w.width ≤ 30 ∧ p = r2Program := by
  unfold choose at hc
  split at hc
  · cases hc; exact ⟨by assumption, rfl⟩
  · split at hc <;> cases hc

theorem choose_twoWords_inv {w : Bounds} {p : Ir.ArrayProgram} (hc : choose w = .twoWords p) :
    w.width ≤ 62 ∧ p = r3Program := by
  unfold choose at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc; exact ⟨by assumption, rfl⟩
    · cases hc

/-! ## Q9: the chosen program agrees with R1 within the bounds -/

/-- **One word:** the chosen `Ir.Program` reads back as `sum4` on every input within the bounds. -/
theorem choose_oneWord_agrees {w : Bounds} {p : Ir.Program} (hc : choose w = .oneWord p)
    {a b c d : Int} (h : w.Holds a b c d) :
    (p.eval [enc32 a, enc32 b, enc32 c, enc32 d]).map BitVec.toInt = some (sum4 a b c d) := by
  obtain ⟨hw, rfl⟩ := choose_oneWord_inv hc
  obtain ⟨ha, hb, hc, hd⟩ := Bounds.holds_width h
  exact r2Program_agrees
    (dom32_of_fits30 (fits_mono hw ha) (fits_mono hw hb) (fits_mono hw hc) (fits_mono hw hd))

/-- **Two words:** the chosen `Ir.ArrayProgram` returns two words that stand for `sum4` on
every input within the bounds. -/
theorem choose_twoWords_agrees {w : Bounds} {p : Ir.ArrayProgram} (hc : choose w = .twoWords p)
    {a b c d : Int} (h : w.Holds a b c d) :
    ∃ v : W2, p.eval (W2.args (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)) = some [v.hi, v.lo] ∧
      v.val = sum4 a b c d := by
  obtain ⟨hw, rfl⟩ := choose_twoWords_inv hc
  obtain ⟨ha, hb, hc, hd⟩ := Bounds.holds_width h
  exact r3Program_agrees
    (dom64_of_fits62 (fits_mono hw ha) (fits_mono hw hb) (fits_mono hw hc) (fits_mono hw hd))

/-! ## Q10: the same through the existing checked lowering to the Rust AST -/

/-- **One word, Rust AST:** the checked lowering of the chosen program succeeds, and the Rust
function reads back as `sum4` on every input within the bounds. -/
theorem choose_oneWord_rust (name : String) {w : Bounds} {p : Ir.Program}
    (hc : choose w = .oneWord p) {a b c d : Int} (h : w.Holds a b c d) :
    ∃ f, p.toRust? name = .ok f ∧
      (f.eval [enc32 a, enc32 b, enc32 c, enc32 d]).map BitVec.toInt = some (sum4 a b c d) := by
  have hp : p.checked = true := (choose_oneWord_inv hc).2 ▸ r2Program_checked
  obtain ⟨f, hf⟩ := (Ir.Program.toRust?_ok_iff name p).2 hp
  exact ⟨f, hf, (Ir.Program.toRust?_eval name p f hf _).symm ▸ choose_oneWord_agrees hc h⟩

/-- **Two words, Rust AST:** as `choose_oneWord_rust`, for the two-word program. -/
theorem choose_twoWords_rust (name : String) {w : Bounds} {p : Ir.ArrayProgram}
    (hc : choose w = .twoWords p) {a b c d : Int} (h : w.Holds a b c d) :
    ∃ f, p.toRust? name = .ok f ∧ ∃ v : W2,
      f.eval (W2.args (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)) = some [v.hi, v.lo] ∧
        v.val = sum4 a b c d := by
  have hp : p.checked = true := (choose_twoWords_inv hc).2 ▸ r3Program_checked
  obtain ⟨f, hf⟩ := (Ir.ArrayProgram.toRust?_ok_iff name p).2 hp
  exact ⟨f, hf, (Ir.ArrayProgram.toRust?_eval name p f hf _).symm ▸ choose_twoWords_agrees hc h⟩

end LeanNativeFrontend.M3
