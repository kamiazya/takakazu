import RealizationRelations.Words
import OverflowPolicy.Kernel
import Evident.Verification.Assurance

/-!
# The chain of evidence from a domain to target execution

For one operation, `+` of integers modulo `2^32`, the chain has four links:

1. domain to representation: `+` of `BitVec 32` preserves `+` of `Int` under `mod32`
   (`mod32_add`), and every word stands for an integer (`mod32_total`), so the statements
   below are not vacuous;
2. representation to IR program: the program `OverflowPolicy.u32WrappingAdd` of the shared IR
   returns `a + b` (`program_add`, from `OverflowPolicy.u32WrappingAdd_eval`);
3. IR program to target AST: the Rust and the WGSL AST lowered from the program return what
   the program returns (`OverflowPolicy.rust_eval`, `OverflowPolicy.wgsl_eval`, which apply
   `Evidentc.Ir.Program.toRust?_eval` and `Evidentc.Ir.Program.toWgsl?_eval`);
4. target AST to tool behaviour: that the printed text is the AST, and that rustc or a WGSL
   implementation executes it as the AST semantics says.

Links 1 to 3 are theorems, and their composite is one (`rust_ast_realizes`,
`wgsl_ast_realizes`): the ASTs realize `+` of integers modulo `2^32`. Link 4 is not a statement
about Lean objects and has no theorem; this package prints no target text and runs no tool, so
here it is an assumption. `experiments/overflow-policy` emits the text of this function and
tests it.

The statuses combine by the assurance model of evident-std (`Evident.Verification.Assurance`): a
conclusion derived from premises has the greatest lower bound of their statuses. The record
`links` holds the four links with their statuses, and the end-to-end claim derived from them
is `assumed`, carrying the assumption by name (`endToEnd_status`); with link 4 tested instead,
it is `tested` (`endToEnd_tested`). In general a conclusion is `proven` only if every premise
is (`chain_proven_iff`), so no change of the first three links makes the end-to-end claim
proven.
-/

namespace RealizationRelations

open OverflowPolicy Evident.Verification.Assurance

/-- Link 2: the program returns the sum of words. -/
theorem program_add (a b : BitVec 32) : u32WrappingAdd.eval [a, b] = some (a + b) := by
  rw [u32WrappingAdd_eval]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [U32.wrappingAdd, BitVec.toNat_add]

/-- Links 1 and 2: the program realizes `+` of integers modulo `2^32`. -/
theorem program_realizes {a b : BitVec 32} {x y : Int} (ha : mod32.rel a x) (hb : mod32.rel b y) :
    ∃ w, u32WrappingAdd.eval [a, b] = some w ∧ mod32.rel w (x + y) :=
  ⟨a + b, program_add a b, mod32_add a b x y ha hb trivial⟩

/-- The name of the function in the target ASTs, as `experiments/overflow-policy` emits it. -/
def fnName : String := "u32_wrapping_add"

/-- Links 1 to 3 for Rust: the Rust AST realizes `+` of integers modulo `2^32`, under the
semantics `Evidentc.Rust.U32FnDef.eval`. -/
theorem rust_ast_realizes {a b : BitVec 32} {x y : Int} (ha : mod32.rel a x)
    (hb : mod32.rel b y) :
    ∃ w, (rustOf fnName u32WrappingAdd).eval [a, b] = some w ∧ mod32.rel w (x + y) := by
  rw [rust_eval _ _ programs_checked.1]
  exact program_realizes ha hb

/-- Links 1 to 3 for WGSL: the WGSL AST realizes `+` of integers modulo `2^32`, under the
semantics `Evidentc.Wgsl.U32FnDef.eval`. -/
theorem wgsl_ast_realizes {a b : BitVec 32} {x y : Int} (ha : mod32.rel a x)
    (hb : mod32.rel b y) :
    ∃ w, (wgslOf fnName u32WrappingAdd).eval [a, b] = some w ∧ mod32.rel w (x + y) := by
  rw [wgsl_eval _ _ programs_checked.1]
  exact program_realizes ha hb

/-! ## The statuses of the links -/

/-- A link of the chain, as a claim with no premises. -/
def link (id : String) (status : Status) (evidence scope : String) : Claim :=
  { id := id, status := status, evidence := evidence, scope := scope, premises := [],
    assumptions := [] }

/-- The four links for `+` of integers modulo `2^32`, with the status `last` of the link from
the target AST to tool behaviour. -/
def linksWith (last : Status) (lastEvidence : String) : List Claim := [
  link "link_domain_to_representation" .proven
    "RealizationRelations.mod32_add, RealizationRelations.mod32_total"
    "+ of BitVec 32 preserves + of Int under the reading of a word as an integer modulo 2^32 (RealizationRelations.mod32), for all words and all integers, and every word stands for an integer, so the statement is not vacuous",
  link "link_representation_to_ir" .proven
    "RealizationRelations.program_add, RealizationRelations.program_realizes, from OverflowPolicy.u32WrappingAdd_eval"
    "the program OverflowPolicy.u32WrappingAdd of the shared IR returns a + b on every pair of words under the semantics Evidentc.Ir.Program.eval, so it realizes + of integers modulo 2^32",
  link "link_ir_to_target_ast" .proven
    "RealizationRelations.rust_ast_realizes, RealizationRelations.wgsl_ast_realizes, from OverflowPolicy.rust_eval and OverflowPolicy.wgsl_eval (Evidentc.Ir.Program.toRust?_eval, Evidentc.Ir.Program.toWgsl?_eval)"
    "the Rust AST and the WGSL AST lowered from that program realize + of integers modulo 2^32 under the semantics Evidentc.Rust.U32FnDef.eval and Evidentc.Wgsl.U32FnDef.eval. A statement about the ASTs, not about printed text or a tool",
  link "link_target_ast_to_tool" last lastEvidence
    "the text printed from the ASTs is those ASTs, and a Rust compiler or a WGSL implementation executes it as the AST semantics says"]

/-- The four links as this package has them: the last is an assumption. -/
def links : List Claim :=
  linksWith .assumed
    "none in this package: it prints no Rust or WGSL text and runs no compiler, validator or GPU. experiments/overflow-policy emits the text of this function and tests it"

/-- The end-to-end claim, derived from the links. -/
def endToEndOf (ps : List Claim) : Claim :=
  derive "target_execution_realizes_domain"
    "derived from the four links by Evident.Verification.Assurance.derive: the greatest lower bound of their statuses"
    "target execution of u32_wrapping_add realizes + of integers modulo 2^32"
    ps

/-- The end-to-end claim of this package. -/
def endToEnd : Claim := endToEndOf links

/-- **The end-to-end claim is `assumed`**, and carries the assumption by the id of the fourth
link. -/
theorem endToEnd_status :
    endToEnd.status = .assumed ∧ endToEnd.assumptions = ["link_target_ast_to_tool"] := by
  decide

/-- With the fourth link tested, the end-to-end claim is `tested`, and carries no assumption. -/
theorem endToEnd_tested (evidence : String) :
    (endToEndOf (linksWith .tested evidence)).status = .tested ∧
      (endToEndOf (linksWith .tested evidence)).assumptions = [] := by
  constructor <;> rfl

/-- **A conclusion is `proven` only if every premise is**: with premises, the derived status
is `proven` exactly when each premise is `proven`
(`Evident.Verification.Assurance.combineStatus_le`, `Evident.Verification.Assurance.le_combineStatus`). -/
theorem chain_proven_iff {ps : List Claim} (hne : ps ≠ []) :
    combineStatus ps = .proven ↔ ∀ p ∈ ps, p.status = .proven := by
  constructor
  · intro h p hp
    have := combineStatus_le hp
    rw [h] at this
    exact Status.le_antisymm (Status.le_proven _) this
  · intro h
    exact Status.le_antisymm (Status.le_proven _)
      (le_combineStatus hne fun p hp => by rw [h p hp]; exact Status.le_refl _)

/-- So whatever the statuses of the first three links, the end-to-end claim is not `proven`
while the fourth link is not. -/
theorem endToEnd_not_proven {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (h : p.status ≠ .proven) : (endToEndOf ps).status ≠ .proven := fun hs => by
  have hle : (endToEndOf ps).status ≤ combineStatus ps := derive_status_le _ _ _ ps
  rw [hs] at hle
  exact h ((chain_proven_iff (List.ne_nil_of_mem hp)).1
    (Status.le_antisymm (Status.le_proven _) hle) p hp)

end RealizationRelations
