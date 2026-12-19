import Evidentc.Outcomes
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Candidate: declared outcomes realized as a status word and a value word

**Candidate fragment under research. This module declares no guarantee of the Rust or WGSL
backend.** It is not imported by the root module `Evidentc` or by any entry module, and no
existing lowering entry point is widened to accept anything new: the programs it is about are
ordinary `Ir.ArrayProgram`s, lowered by the existing checked lowerings. The pre-registration of
the study is `RESEARCH.md` next to this file's directory `StatusValue/`.

An outcome of `Evidentc.Outcomes` with a `u32` value and a `u32` payload,
`Outcome (BitVec 32) (BitVec 32)`, is written as two words `[status, value]`: status `0` is a
success and the value word is its value; status `i + 1` (`code i`) is the failure whose name is
at position `i` of a list of names, and the value word is its payload. For a declaration `d`
the list is `names d`, the names of its failure cases in their order of precedence.

* `encode names o` gives the two words of `o`, or `none` when `o` is a failure whose name is
  not listed; `decode names ws` is total (a function on every list of words) and gives `none`
  on a list that is not two words or whose status is not `0` and not the code of a listed name.
* `decode_encode`: decoding the words of a listed outcome gives it back (when there are fewer
  than `2^32` names); `encode_injective` follows. `code_ne_zero` and `code_injective`: the
  status codes of success and of the listed failures are pairwise distinct.
* `realized d run enc x` is the outcome that a function on words `run` returns at the input
  `x`, encoded as arguments by `enc` and decoded with `names d`. `Realizes req d p enc` says
  that the IR program `p` decodes on every declared input, and that the outcome function it
  realizes is `Certified` against `d` and `req` (`Evidentc.Outcomes.Certified`, not a copy).
* `Realizes.rust`, `Realizes.wgsl` and their forms for the checked lowerings
  (`Realizes.rust?`, `Realizes.wgsl?`): when `p` is `ArrayProgram.checked`, the Rust and WGSL
  functions that the existing lowerings produce realize the same outcome function, so they are
  `Certified` too, and on every declared input their decoded result is an outcome that `d`
  admits (`Realizes.admits_rust`, `Realizes.admits_wgsl`). These follow from
  `Ir.ArrayProgram.toRust_eval` and `Ir.ArrayProgram.toWgsl_eval`: they hold relative to the
  semantics of the Rust and WGSL ASTs (`Evidentc.Target.Rust`, `Evidentc.Target.Wgsl`) and say
  nothing of printing, compilation or execution.
-/

namespace Evidentc.Outcomes.StatusValue

open Evidentc Evidentc.Outcomes

/-- An outcome with a `u32` value and a `u32` payload. -/
abbrev Out := Outcome (BitVec 32) (BitVec 32)

variable {α : Type}

/-- The status code of the failure at position `i`. -/
def code (i : Nat) : BitVec 32 := BitVec.ofNat 32 (i + 1)

/-- The first position of `n` in a list of names. -/
def posOf (n : String) : List String → Option Nat
  | [] => none
  | m :: ms => if m = n then some 0 else (posOf n ms).map (· + 1)

/-- The two words of an outcome, or `none` for a failure whose name is not listed. -/
def encode (names : List String) : Out → Option (List (BitVec 32))
  | .ok v => some [0, v]
  | .err n e => (posOf n names).map fun i => [code i, e]

/-- The outcome that two words encode, or `none`. Defined on every list of words. -/
def decode (names : List String) : List (BitVec 32) → Option Out
  | [s, v] => if s = 0 then some (.ok v) else names[s.toNat - 1]?.map fun n => .err n v
  | _ => none

/-- The names of a declaration's failure cases, in their order of precedence. -/
def names {β ε : Type} (d : Decl α β ε) : List String := d.failures.map (·.name)

/-! ## The encoding -/

theorem posOf_spec (n : String) :
    ∀ (ns : List String) (i : Nat), posOf n ns = some i → i < ns.length ∧ ns[i]? = some n
  | [], i, h => by simp [posOf] at h
  | m :: ms, i, h => by
    by_cases hm : m = n
    · simp only [posOf, hm, ite_true, Option.some.injEq] at h
      subst h hm
      simp
    · simp only [posOf, hm, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨h1, h2⟩ := posOf_spec n ms j hj
      exact ⟨by simp; omega, by simpa using h2⟩

theorem posOf_isSome_of_mem (n : String) :
    ∀ (ns : List String), n ∈ ns → (posOf n ns).isSome = true
  | [], h => by simp at h
  | m :: ms, h => by
    by_cases hm : m = n
    · simp [posOf, hm]
    · simp only [posOf, hm, ite_false, Option.isSome_map]
      exact posOf_isSome_of_mem n ms (by simp at h; rcases h with h | h; exact absurd h.symm hm; exact h)

theorem code_toNat (i : Nat) (h : i + 1 < 2 ^ 32) : (code i).toNat = i + 1 := by
  simp [code, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The status code of a listed failure is not the code of success. -/
theorem code_ne_zero (i : Nat) (h : i + 1 < 2 ^ 32) : code i ≠ 0 := by
  intro hc
  have := code_toNat i h
  rw [hc] at this
  simp at this

/-- Distinct positions have distinct status codes. -/
theorem code_injective (i j : Nat) (hi : i + 1 < 2 ^ 32) (hj : j + 1 < 2 ^ 32)
    (h : code i = code j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [code_toNat i hi, code_toNat j hj] at this
  omega

/-- Decoding the words of a listed outcome gives it back. -/
theorem decode_encode (ns : List String) (hlen : ns.length < 2 ^ 32) (o : Out)
    (ws : List (BitVec 32)) (h : encode ns o = some ws) : decode ns ws = some o := by
  cases o with
  | ok v =>
    simp only [encode, Option.some.injEq] at h
    subst h
    simp [decode]
  | err n e =>
    simp only [encode, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨hlt, hget⟩ := posOf_spec n ns i hi
    have hc : i + 1 < 2 ^ 32 := by omega
    simp only [decode, code_ne_zero i hc, ite_false, code_toNat i hc, Nat.add_sub_cancel, hget,
      Option.map_some]

/-- The encoding is injective on the listed outcomes. -/
theorem encode_injective (ns : List String) (hlen : ns.length < 2 ^ 32) (o₁ o₂ : Out)
    (ws : List (BitVec 32)) (h₁ : encode ns o₁ = some ws) (h₂ : encode ns o₂ = some ws) :
    o₁ = o₂ := by
  have e₁ := decode_encode ns hlen o₁ ws h₁
  have e₂ := decode_encode ns hlen o₂ ws h₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-! ## Realizations -/

/-- The decoded result of a function on words at the encoded input `x`. -/
def decodeRun (ns : List String) (run : List (BitVec 32) → Option (List (BitVec 32)))
    (enc : α → List (BitVec 32)) (x : α) : Option Out :=
  (run (enc x)).bind (decode ns)

/-- The outcome function that `run` realizes. Where the result does not decode, the value is
the failure `"undecodable"`; `Realizes` requires that this never happens on a declared input. -/
def realized {β ε : Type} (d : Decl α β ε) (run : List (BitVec 32) → Option (List (BitVec 32)))
    (enc : α → List (BitVec 32)) (x : α) : Out :=
  (decodeRun (names d) run enc x).getD (.err "undecodable" 0)

/-- The program `p`, with the inputs encoded by `enc`, decodes on every declared input, and the
outcome function it realizes is `Certified`.

`Realizes` is about the IR semantics only and does not express safety: the IR gives `a / 0` the
value `0`, so a program that divides by zero can realize a declaration
(`unguarded_realizes` in `StatusValue/Controls.lean`). What the lifting theorems below say of
the lowered functions rests on their hypothesis `hc : p.checked = true` (through
`Ir.ArrayProgram.toRust_eval` and `Ir.ArrayProgram.toWgsl_eval`), not on `Realizes`. -/
structure Realizes (req : Requirement α) (d : Decl α (BitVec 32) (BitVec 32))
    (p : Ir.ArrayProgram) (enc : α → List (BitVec 32)) : Prop where
  decodes : ∀ x, d.space x = true → (decodeRun (names d) p.eval enc x).isSome = true
  certified : Certified req d (realized d p.eval enc)

/-- On a declared input, the decoded result of a realization is an outcome the declaration
admits. -/
theorem Realizes.admits {req : Requirement α} {d : Decl α (BitVec 32) (BitVec 32)}
    {p : Ir.ArrayProgram} {enc : α → List (BitVec 32)} (h : Realizes req d p enc) (x : α)
    (hx : d.space x = true) :
    ∃ o, decodeRun (names d) p.eval enc x = some o ∧ d.Admits x o := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h.decodes x hx)
  refine ⟨o, ho, ?_⟩
  have hr : realized d p.eval enc x = o := by simp [realized, ho]
  have hsat := h.certified.1
  cases o with
  | ok v => exact hsat.successSound x hx v hr
  | err n e => exact hsat.failureSound x hx n e hr

/-- `Certified` depends on the implementation only on the declared space. -/
theorem certified_congr {β ε : Type} {req : Requirement α} {d : Decl α β ε}
    {f g : α → Outcome β ε} (hfg : ∀ x, d.space x = true → f x = g x)
    (h : Certified req d f) : Certified req d g := by
  obtain ⟨s, hj⟩ := h
  refine ⟨⟨s.covers, s.allowed, s.distinct, s.nonVacuous, s.successReachable, s.total,
    ?_, ?_, ?_, ?_⟩, hj⟩
  · intro x hx n e he; rw [← hfg x hx] at he; exact s.failureSound x hx n e he
  · intro x hx n e he; rw [← hfg x hx]; exact s.failureComplete x hx n e he
  · intro x hx v hv; rw [← hfg x hx] at hv; exact s.successSound x hx v hv
  · intro x hx he; rw [← hfg x hx]; exact s.successComplete x hx he

/-! ## The lowered functions -/

section Lowered

variable {req : Requirement α} {d : Decl α (BitVec 32) (BitVec 32)} {p : Ir.ArrayProgram}
  {enc : α → List (BitVec 32)}

/-- The Rust function of a checked program decodes as the program does. -/
theorem decodeRun_rust (name : String) (hc : p.checked = true) (x : α) :
    decodeRun (names d) (p.toRust name).eval enc x = decodeRun (names d) p.eval enc x := by
  simp only [decodeRun, Ir.ArrayProgram.toRust_eval name p hc]

/-- The WGSL function of a checked program decodes as the program does. -/
theorem decodeRun_wgsl (name : String) (hc : p.checked = true) (x : α) :
    decodeRun (names d) (p.toWgsl name).eval enc x = decodeRun (names d) p.eval enc x := by
  simp only [decodeRun, Ir.ArrayProgram.toWgsl_eval name p hc]

/-- The Rust function of a checked realization is a `Certified` realization of the same
declaration, and decodes on every declared input. -/
theorem Realizes.rust (h : Realizes req d p enc) (name : String) (hc : p.checked = true) :
    (∀ x, d.space x = true → (decodeRun (names d) (p.toRust name).eval enc x).isSome = true) ∧
      Certified req d (realized d (p.toRust name).eval enc) := by
  refine ⟨fun x hx => by rw [decodeRun_rust name hc]; exact h.decodes x hx, ?_⟩
  refine certified_congr (fun x _ => ?_) h.certified
  simp only [realized, decodeRun_rust name hc]

/-- The WGSL function of a checked realization is a `Certified` realization of the same
declaration, and decodes on every declared input. -/
theorem Realizes.wgsl (h : Realizes req d p enc) (name : String) (hc : p.checked = true) :
    (∀ x, d.space x = true → (decodeRun (names d) (p.toWgsl name).eval enc x).isSome = true) ∧
      Certified req d (realized d (p.toWgsl name).eval enc) := by
  refine ⟨fun x hx => by rw [decodeRun_wgsl name hc]; exact h.decodes x hx, ?_⟩
  refine certified_congr (fun x _ => ?_) h.certified
  simp only [realized, decodeRun_wgsl name hc]

/-- On a declared input, the decoded result of the Rust function of a checked realization is
an outcome the declaration admits. -/
theorem Realizes.admits_rust (h : Realizes req d p enc) (name : String) (hc : p.checked = true)
    (x : α) (hx : d.space x = true) :
    ∃ o, decodeRun (names d) (p.toRust name).eval enc x = some o ∧ d.Admits x o := by
  rw [decodeRun_rust name hc]; exact h.admits x hx

/-- On a declared input, the decoded result of the WGSL function of a checked realization is
an outcome the declaration admits. -/
theorem Realizes.admits_wgsl (h : Realizes req d p enc) (name : String) (hc : p.checked = true)
    (x : α) (hx : d.space x = true) :
    ∃ o, decodeRun (names d) (p.toWgsl name).eval enc x = some o ∧ d.Admits x o := by
  rw [decodeRun_wgsl name hc]; exact h.admits x hx

/-- Whenever the checked Rust lowering succeeds, its function decodes as the program does. -/
theorem Realizes.rust? (h : Realizes req d p enc) (name : String) (f : Rust.ArrayFnDef)
    (hf : p.toRust? name = .ok f) (x : α) (hx : d.space x = true) :
    ∃ o, decodeRun (names d) f.eval enc x = some o ∧ d.Admits x o := by
  have : decodeRun (names d) f.eval enc x = decodeRun (names d) p.eval enc x := by
    simp only [decodeRun, Ir.ArrayProgram.toRust?_eval name p f hf]
  rw [this]; exact h.admits x hx

/-- Whenever the checked WGSL lowering succeeds, its function decodes as the program does. -/
theorem Realizes.wgsl? (h : Realizes req d p enc) (name : String) (f : Wgsl.ArrayFnDef)
    (hf : p.toWgsl? name = .ok f) (x : α) (hx : d.space x = true) :
    ∃ o, decodeRun (names d) f.eval enc x = some o ∧ d.Admits x o := by
  have : decodeRun (names d) f.eval enc x = decodeRun (names d) p.eval enc x := by
    simp only [decodeRun, Ir.ArrayProgram.toWgsl?_eval name p f hf]
  rw [this]; exact h.admits x hx

end Lowered

end Evidentc.Outcomes.StatusValue
