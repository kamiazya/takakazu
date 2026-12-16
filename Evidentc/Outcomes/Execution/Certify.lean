import Evidentc.Outcomes.Execution.Bound
import Evidentc.Outcomes

/-!
# End to end: an accepted program whose outcomes satisfy a phase-1 declaration

The outcome semantics of failure-outcomes, now `Evidentc.Outcomes`, certifies a Lean function
`α → Outcome β ε` against a declaration (`Certified req d impl`). Here the function is the
program's outcome in the strict semantics at its static fuel bound (`Program.outcome`), read
through an encoding of the declared inputs (`enc`, the host's encoding of an input as arguments
and arrays) and a decoding of the payload words (`dec`, the host's reading of a failure
payload). Both are trusted host code, stated as parameters.

`Realizes req d p pre enc dec` says: the program is accepted (safety under `pre` and the fuel
bound), every declared input is encoded to a state that meets `pre` (the host precondition is
established on the whole declared space), and the outcome function is `Certified`.
`Realizes.exec` is what that gives about executions: for every declared input, every policy and
every fuel at least the bound, the run returns one outcome, and the declaration admits it. No
input of the declared space reaches an abnormal event, exhausts the fuel or depends on a
target's treatment of such events.
-/

namespace Evidentc.Outcomes.Execution

open Evidentc Evidentc.Outcomes

/-- The outcome in the strict semantics at the static bound. `abnormal` is never returned by an
accepted program from an input that meets its precondition (`Realizes.exec`). -/
def Program.outcome (p : Program) (inp : Input) : Outcome U32 (List U32) :=
  match p.run Policy.strict p.bound inp with
  | .ok o => o
  | _ => .err "abnormal" []

/-- An outcome with its payload decoded. -/
def decodeOut {ε : Type} (dec : List U32 → ε) : Outcome U32 (List U32) → Outcome U32 ε
  | .ok v => .ok v
  | .err n e => .err n (dec e)

structure Realizes {α ε : Type} (req : Requirement α) (d : Decl α U32 ε) (p : Program)
    (pre : List Fact) (enc : α → Input) (dec : List U32 → ε) : Prop where
  accepted : p.accepts pre = true
  host : ∀ x, d.space x = true → Inv pre (p.init (enc x))
  certified : Certified req d (fun x => decodeOut dec (p.outcome (enc x)))

theorem admits_of_satisfies {α β ε : Type} {req : Requirement α} {d : Decl α β ε}
    {impl : α → Outcome β ε} (h : Satisfies req d impl) (x : α) (hx : d.space x = true) :
    d.Admits x (impl x) := by
  cases hi : impl x with
  | ok v => exact h.successSound x hx v hi
  | err n e => exact h.failureSound x hx n e hi

/-- Every declared input: one outcome for every policy and every fuel at least the bound, and
the declaration admits it. -/
theorem Realizes.exec {α ε : Type} {req : Requirement α} {d : Decl α U32 ε} {p : Program}
    {pre : List Fact} {enc : α → Input} {dec : List U32 → ε} (h : Realizes req d p pre enc dec)
    (x : α) (hx : d.space x = true) :
    ∃ o, d.Admits x (decodeOut dec o) ∧ ∀ pol n, p.bound ≤ n → p.run pol n (enc x) = .ok o := by
  obtain ⟨o, ho⟩ := accepts_returns h.accepted (enc x) (h.host x hx)
  refine ⟨o, ?_, ho⟩
  have ha := admits_of_satisfies h.certified.1 x hx
  simp only [Program.outcome, ho Policy.strict p.bound (Nat.le_refl _)] at ha
  exact ha

/-- How a `Realizes` is obtained: the two analyses, the host precondition on the declared space,
and the phase-1 check (with justification) of the outcome function. -/
theorem realizes_of_check {α ε : Type} [DecidableEq ε] {req : Requirement α} {d : Decl α U32 ε}
    {p : Program} {pre : List Fact} {enc : α → Input} {dec : List U32 → ε}
    (ha : p.accepts pre = true) (hh : ∀ x, d.space x = true → Inv pre (p.init (enc x)))
    (hs : staticCheck req d = true)
    (hp : ∀ x, checkAt req d (fun x => decodeOut dec (p.outcome (enc x))) x = true)
    (hj : d.Justified) : Realizes req d p pre enc dec :=
  ⟨ha, hh, satisfies_of_check req d _ hs hp, hj⟩

end Evidentc.Outcomes.Execution
