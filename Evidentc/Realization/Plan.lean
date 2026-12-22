import Evident.Computation.Realization
import Evident.Verification.Assurance
import Evidentc.Backend.Split
import Evidentc.Claim
import Evidentc.Frontend.Translate
import Evidentc.Target.Identifier
import Evidentc.Transform.Refusal

/-!
# Checking a plan and generating code from it

A need, a realization and the fit of one to the other are stated with Evident alone
(`Evident.Computation.Realization`), for any type of compute sites. This module is the
compiler's side: the plan, its check and the code generated from it.

* `Site`, the compute sites of the compiler: its targets (`Backend.Target`);
* `Plan m need`, a plan: for a model and a need at the compiler's sites, the realization that
  was chosen, named explicitly as a term, the site at which it runs (a realization names
  none), the id of the claim that records its evidence, and the proof that its contract fits
  at that site;
* `Plan.meets` and `Plan.serves`, that a plan gives the need's accuracy on the need's inputs
  (`Fit.meets` and `Fit.serves` of the chosen realization);
* `Convention I`, the calling convention of generated code for the interface `I` of a use:
  the arguments for a representation of an input, and the result's representation from the
  word a generated function returns. Like the interface, it is the use's: whoever asks for
  code supplies it, and a lowering does not choose it;
* `Bounds need conv`, one interval for each argument word of the convention, with the proof
  that the arguments passed for every input the use supplies are inside them;
* `wordInterface` and `wordConvention`, the plain case: one word in and one word out, each
  read as its number, passed and returned as it is;
* `Lowering conv impl`, a path from the implementation function `impl` to the code
  generators through the `u32` frontend (`Frontend.Model`), for the convention `conv`. It is a
  separate structure and not a field of an implementation: an implementation need not have
  one. It holds the frontend model and the proof (`agrees`) that this model, called by the
  convention, computes `impl`. Its type is indexed by the convention and by the function, not
  by a realization or its label: it reads no contract, no site and no label, so one lowering
  serves every contract stated of the function, every site and every label. A lowering of one
  function is not accepted for another, and a lowering has no reading of its own in which to
  compute;
* `Request`, what is asked of the evidence when a plan is checked: the level of the chosen
  realization's claim, an `Evidentc.Level` (`proven` or `tested`), and further requirements
  (`Further`), each a requirement of the assurance model with the `Evidentc.Level` that it
  asks. A need (`Evident.Computation.Need`) states neither: it is the mathematical
  requirement, and the request is the compiler's side of a use;
* `Code` and `Plan.code?`, the function generated for the chosen realization at the plan's site,
  under a function name that the printers may emit (`Target.validName`). `Plan.code?` checks
  no claim and no site: it is the generation step of the check, public because the theorems
  are stated with it, and what it returns is not code from a plan that passed. "No code
  without a passed check" is a property of `Plan.toRust?` and `Plan.toWgsl?` only;
* `Refusal`, why a plan is not carried out, with its kind (`Transform.Refusal.Kind`);
* `Plan.check req claims available p l b name`, the check, which returns the generated function
  or every refusal: the function is generated, the chosen site is among the available ones,
  and the claims meet `Plan.requirements`. The verdict on the requirements is that of
  `Evident.Verification.Assurance.check`, which is called and not redefined;
* `Plan.toRust?` and `Plan.toWgsl?`: the function of a plan that passes the check, when the
  plan's site is that target. Neither generates anything of its own: each returns the
  function that the check accepted, so no code is returned from a plan that does not pass;
* `Plan.toRust?_meets` and `Plan.toWgsl?_meets`: on the arguments of every representation of
  an input the use supplies, the generated function returns a word, and the value read from
  it relates to the model's value as the need requires. `Plan.toRust?_checked` and
  `Plan.toWgsl?_checked`: a plan from which code was returned passed the check, with that
  code. `Plan.toRust?_name` and `Plan.toWgsl?_name`: the name of the returned function is
  the name asked, and a name that the printers may emit.

**What the claim of a realization must be about.** A plan states the id of the claim for its
chosen realization, which is free text. The check does not rely on it alone. The requirement
that a plan puts on that claim (`Plan.claimRequirement`) states, in the two fields that the
assurance model has for it:

* a subject, `subject site code.print`: the chosen site with the full text that the printer
  gives for the function generated from the lowering of the chosen realization, under the
  name asked. Nobody writes it: `Plan.check` computes it from the code it is about to return;
* an input range, `Lowering.range`: the intervals of the `Bounds`, each on the parameter name
  of the lowered model at its position. The names are those of the generated function, and
  the intervals are proved to contain the arguments of the use.

The assurance model reads for a requirement only the claims with its id and its subject, and
only a claim whose range covers the asked one supports it. So a plan passes only with a claim
that has the id that the plan states, is about the very text that is returned, at the
plan's site, and states a range that contains the arguments passed for every input of the use
(`Plan.check_evidence`). A claim of another realization, issued about another text, does not
stand for it, also when the two plans state one id. A claim that states no subject, or
no range, is not read or does not cover.

**What is a theorem, and what is evaluated.** The part of that requirement that does not
depend on the printed text is a computable test of a claim, `Plan.admits`: the id, a subject
that begins with the plan's site, the level without an assumption, and a range that the
asked one is inside. A plan passes only with a claim that the test admits
(`Plan.check_admits`), so when the test admits no claim at hand the plan is refused for
every list of sites and every name (`Plan.check_refused`). In the same way a plan is refused
when a further requirement does not hold of the claims (`Plan.check_refused_further`), when
its site is not available (`Plan.check_refused_site`), and, whatever the claims and the
sites, when the name is one that the printers may not emit (`Plan.check_invalidName`). The
kernel evaluates the test, and the rejections that follow from it are theorems on the
fixtures (`Negative`): no claim, a level below the one asked, a claim that rests on an
assumption, another id, no subject, no range, the other site, a narrower range, another
variable, a range split in two, a claim that is `refuted`, `unknown` or `assumed`, a further
requirement that is not met (about another subject, over a narrower range, or over a range
split in two), and a site that is not available. Three kinds of outcome depend on the text
that the printer gives and are evaluated by `#guard`, since the kernel does not evaluate the
printer (`Template.fill` is `partial`): that a correctly stated claim passes, that a claim
about the text of another function is refused, and that a claim about the text under another
name is refused. No theorem here states what the text of a particular
function is: the theorems are about the term `code.print`, for every plan.

**How such a claim is issued is not decided here.** The subject is the site and the full text
of the function, on several lines. The command-line syntax of a requirement
(`claim@subject=level/a+b`, items separated by `,`: `Evidentc.Claim`) cannot write it in
general: there the subject is the text between the first `@` and the `=` and contains neither
`=` nor `,`, while the printed text of a function contains `,` when it has more than one
parameter and `=` when it has a binding (`let x = e;`). Nor does that syntax write a range:
every requirement read from it asks for none (`Evidentc.parseAllowingProfile_domain`), and the
requirement on the chosen realization's claim always asks for one. A manifest claim has
neither a subject nor a range; the tables that give them to it
(`Evidentc.Claim.toStdWithAboutOver`) are passed by a generator. Here a claim is a value of
`Evident.Verification.Assurance.Claim` that the caller of `Plan.check` constructs; in which
file format or by which tool such a claim is written, read and issued is open.

What this binding does not establish: that the issuer of a claim examined the text it names;
that the issuer reads a variable of the range as the parameter of that name, with its
unsigned value; and that the id means the same guarantee to the issuer as to the realization.
Whoever issues a claim with the id that a plan states, about the text generated for the
plan's realization, makes that plan pass: the subject fixes the code, and the id is a
convention. The subject is the printed text, so it changes with the printer, the name asked
and the lowering, and a claim about an earlier text is no longer read.

**The level that can be asked.** The level of a request and of a further requirement is
`Evidentc.Level` (`Evidentc.Claim`), which has `proven` and `tested` only. `refuted`,
`unknown` and `assumed` cannot be asked (`Further.asks_guarantee`), and a claim with one of
these statuses lets no plan pass: the claim that `Plan.check_evidence` gives is `proven` or
`tested`. The check is the assurance model's plain `check`, which allows no assumption, so an
`assumed` claim, which carries itself, is refused at either level.

**The further requirements of a request** (`Request.further`) are passed as they are written,
each with the subject and the range that it states, or with none. They are the requirer's
own statement and are not bound to the generated code.

**What the theorems claim.** They are relative to the interface of the need and to the
convention the caller supplied: the arguments are `conv.args x`, and the value is
`need.interface.readOut (conv.read w)`. For the plain interface and convention that is the
returned word as a number, for the argument word as a number. An interface whose `readOut`
computes the model, or a convention whose `read` computes, would make the same theorem say
little about the generated function. Such a reading is the use's own statement, written in
the need or passed by the caller of the generator: a realization or a lowering cannot
introduce it.

Whether the fit holds is not checked here: a plan cannot be written without its proof. A
plan for a need that supplies no input fits vacuously, and the theorems then say nothing
about its function. What the generated function does on arguments that are not those of an
input the use supplies is not stated. The theorems are about the value of the function's
syntax tree (`eval`); that the printed text means that value in the target language is the
printer's, and is not proved.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification

/-- A compute site: a target of the compiler. -/
abbrev Site := Evidentc.Backend.Target

/-- The name of a site in the subject of a claim. -/
def siteName : Site → String
  | .rust => "rust"
  | .wgsl => "wgsl"

/-- The subject of a claim about generated code: the site, and the full text of the function
as it is printed. -/
def subject (site : Site) (code : String) : String := siteName site ++ ": " ++ code

/-- Why a plan is not carried out. -/
inductive Refusal where
  /-- The chosen site is not among the available ones. -/
  | siteUnavailable (s : Site)
  /-- The claims do not meet a requirement: that on the chosen realization's claim, or one of
  the request. -/
  | unmetAssurance (r : Assurance.Requirement)
  /-- The frontend model of the lowering is refused, with the diagnostic. -/
  | notLowerable (msg : String)
  /-- Code was requested for a target that is not the plan's site. -/
  | siteMismatch (planned requested : Site)
  /-- The name asked for the function is not one that the printers may emit
  (`Target.validName`). -/
  | invalidName (name : String)
  deriving DecidableEq, Repr

/-- The kind of a refusal. -/
def Refusal.kind : Refusal → Transform.Refusal.Kind
  | .siteUnavailable _ => .capability
  | .unmetAssurance _ => .evidence
  | .notLowerable _ => .precondition
  | .siteMismatch _ _ => .capability
  | .invalidName _ => .precondition

/-- A further requirement of a request: a requirement of the assurance model, as that model
defines it, with the level that it asks. The level is an `Evidentc.Level`, so the
requirement asks for `proven` or `tested`, and no other status. -/
structure Further where
  /-- The requirement, passed to the assurance model as it is written. -/
  requirement : Assurance.Requirement
  /-- The level that the requirement asks. -/
  level : Level
  /-- The requirement asks that level. -/
  asks : requirement.required = level.toStatus := by rfl

/-- A further requirement asks for `proven` or `tested`: not for `refuted`, `unknown` or
`assumed`. -/
theorem Further.asks_guarantee (f : Further) :
    f.requirement.required = .proven ∨ f.requirement.required = .tested := by
  rw [f.asks]
  cases f.level
  · exact .inl rfl
  · exact .inr rfl

/-- **No weak claim meets a further requirement.** When the assurance model gives a further
requirement as satisfied, a claim that it reads reaches its level, and that claim is `proven`
or `tested`. -/
theorem Further.satisfied_witness {f : Further} {cs : List Assurance.Claim}
    (h : f.requirement.Satisfied cs) :
    ∃ c ∈ cs, f.requirement.Reads c ∧ f.requirement.required ≤ c.status ∧
      (c.status = .proven ∨ c.status = .tested) := by
  obtain ⟨⟨c, hc, hsup, hgood, _⟩, _⟩ := h
  refine ⟨c, hc, hsup.1, hgood.1, ?_⟩
  have hlevel := hgood.1
  rw [f.asks] at hlevel
  revert hlevel
  generalize f.level = lv
  generalize c.status = st
  cases lv <;> cases st <;> decide

/-- What is asked of the evidence when a plan is checked. It is stated beside the need, which
is the mathematical requirement, by whoever asks for code. -/
structure Request where
  /-- The level required of the claim that records the evidence for the chosen realization
  (`Plan.claim`). -/
  evidence : Level
  /-- The further assurance that is required, whichever realization is chosen. -/
  further : List Further

/-- **A plan.** For the model `m` and the need `need` at the compiler's sites, the realization
that was chosen, named explicitly as a term, the site at which it runs, the id of the claim
that records the evidence for it, and the proof that its contract serves the need at that
site. The realization is one for the need's interface. -/
structure Plan {α : Type} (m : α → Nat) (need : Need Site α) where
  /-- The realization that was chosen. -/
  chosen : Realization m need.interface
  /-- Where the implementation runs. -/
  site : Site
  /-- The id of the assurance claim that records the evidence for the chosen realization. The
  id is text that the author of the plan writes, and by itself it binds nothing: another plan
  can state the same id. What a claim with this id must be about, and over which inputs, is
  not a field: `Plan.claimRequirement` computes both. -/
  claim : String
  /-- The chosen realization's contract serves the need at the plan's site. -/
  fit : Fit need chosen.contract site

variable {α : Type} {m : α → Nat} {need : Need Site α}

/-- A plan gives the need's accuracy: on every representation of an input the use supplies,
the result of the chosen implementation, read as the need reads it, relates to the model's
value as the need requires. -/
theorem Plan.meets (p : Plan m need) (x : need.interface.ρ)
    (h : need.space (need.interface.readIn x)) :
    need.accuracy.Holds (m (need.interface.readIn x))
      (need.interface.readOut (p.chosen.impl.impl x)) :=
  p.fit.meets x h

/-- A plan serves every input the use supplies: the input has a representation, and the result
on it relates to the model's value as the need requires. -/
theorem Plan.serves (p : Plan m need) (a : α) (h : need.space a) :
    ∃ x, need.interface.readIn x = a ∧
      need.accuracy.Holds (m a) (need.interface.readOut (p.chosen.impl.impl x)) :=
  p.fit.serves a h

/-- The calling convention of generated code for the interface `I` of a use. -/
structure Convention {α : Type} (I : Interface α) where
  /-- The arguments of the generated function for a representation of an input. -/
  args : I.ρ → List (BitVec 32)
  /-- The result's representation, from the word the generated function returns. -/
  read : BitVec 32 → I.σ

/-- The plain interface: a word in and a word out, each read as its number. -/
def wordInterface : Interface Nat where
  ρ := BitVec 32
  σ := BitVec 32
  readIn := BitVec.toNat
  readOut := BitVec.toNat

/-- The plain convention: the word is the one argument, and the returned word the result. -/
def wordConvention : Convention wordInterface where
  args := fun x => [x]
  read := fun w => w

/-- The argument words are inside the intervals: there is one interval for each word, and the
unsigned number of each word is in its interval. -/
def Within : List Assurance.Interval → List (BitVec 32) → Prop
  | [], [] => True
  | i :: is, w :: ws => i.Mem (w.toNat : Int) ∧ Within is ws
  | _, _ => False

/-- Bounds on the arguments of a use: one interval for each argument word of the convention,
and the proof that the arguments passed for every input the use supplies are inside them.
Whoever asks for code states the intervals and proves them: they are not taken on trust, and
no variable name is written here. -/
structure Bounds (need : Need Site α) (conv : Convention need.interface) where
  /-- One interval for each argument word, in the order of the arguments. -/
  intervals : List Assurance.Interval
  /-- The arguments of every input the use supplies are inside the intervals. -/
  inside : ∀ x : need.interface.ρ, need.space (need.interface.readIn x) →
    Within intervals (conv.args x)

/-- A path from the implementation function `impl` to the code generators through the `u32`
frontend, for the convention `conv`. -/
structure Lowering {α : Type} {I : Interface α} (conv : Convention I)
    (impl : I.ρ → I.σ) where
  /-- The frontend model, as `model_frontend` reads it from the implementation. -/
  model : Frontend.Model
  /-- The convention passes as many arguments as the model has parameters. -/
  arity : ∀ x, (conv.args x).length = model.params.length
  /-- The frontend model, called by the convention, computes the implementation. -/
  agrees : ∀ x, conv.read (model.denote (conv.args x)) = impl x

/-- The range asked of a claim about the code of a lowering: each interval on the parameter
name of the lowered model at its position. The names are those of the generated function. -/
def Lowering.range {α : Type} {I : Interface α} {conv : Convention I}
    {impl : I.ρ → I.σ} (l : Lowering conv impl) (intervals : List Assurance.Interval) :
    Assurance.Domain :=
  ⟨l.model.params.zip intervals⟩

/-- The arguments of a call as an assignment of the parameter names: the unsigned number of
the argument passed for the parameter, and `0` for any other name. -/
def assignment (params : List String) (ws : List (BitVec 32)) : String → Int :=
  fun v =>
    match (params.zip ws).lookup v with
    | some w => (w.toNat : Int)
    | none => 0

/-- The function generated for a plan, at the plan's site. -/
inductive Code where
  | rust (f : Rust.U32FnDef)
  | wgsl (f : Wgsl.U32FnDef)

/-- The text of the generated function, as its printer gives it. -/
def Code.print : Code → String
  | .rust f => f.print
  | .wgsl f => f.print

variable {conv : Convention need.interface}

/-- The function of the plan's chosen realization at the plan's own site, under the name
`name`. A name that the printers may not emit is refused before anything is generated: the
printers put the name into the text as it is written. **This function checks no claim and no
site.** It is the generation step of `Plan.check`, and a function that it returns is not code
from a plan that passed the check: that is what `Plan.toRust?` and `Plan.toWgsl?` return. -/
def Plan.code? (p : Plan m need) (l : Lowering conv p.chosen.impl.impl) (name : String) :
    Except Refusal Code :=
  if Target.validName name then
    match l.model.toChecked with
    | .ok program =>
      match p.site with
      | .rust =>
        match program.toRust? name with
        | .ok f => .ok (.rust f)
        | .error msg => .error (.notLowerable msg)
      | .wgsl =>
        match program.toWgsl? name with
        | .ok f => .ok (.wgsl f)
        | .error msg => .error (.notLowerable msg)
    | .error msg => .error (.notLowerable msg)
  else .error (.invalidName name)

/-- **What a plan requires of the chosen realization's claim.** The claim with the id that
the plan states, at the level the request asks, about the code `code` at the plan's
site, over the bounds of the use on the parameters of the lowered model (`Lowering.range`).
The argument `code` determines the subject: it is the site with the text that the printer
gives for `code`. `Plan.check` passes the function that it generated, so in the check nobody
writes the subject. No argument of this function is a subject as text or a variable name. -/
def Plan.claimRequirement (req : Request) (p : Plan m need) (l : Lowering conv p.chosen.impl.impl)
    (b : Bounds need conv) (code : Code) : Assurance.Requirement where
  claim := p.claim
  required := req.evidence.toStatus
  subject := some (subject p.site code.print)
  domain := some (l.range b.intervals)

/-- What a plan requires of the claims: the requirement on the chosen realization's claim,
then the further requirements of the request, as they are written. -/
def Plan.requirements (req : Request) (p : Plan m need) (l : Lowering conv p.chosen.impl.impl)
    (b : Bounds need conv) (code : Code) : Assurance.Profile :=
  p.claimRequirement req l b code :: req.further.map (·.requirement)

/-- **Check a plan.** It generates the function of the chosen realization at the plan's site
(`Plan.code?`) and checks the claims against the plan's requirements about that function. It
returns the function, or every refusal: the site first when it is not available; then the
refusal of the generation, and nothing about the claims, since there is then no code for a
claim to be about; or the unmet requirements, that on the chosen realization's claim before
those of the request. -/
def Plan.check (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : Plan m need) (l : Lowering conv p.chosen.impl.impl) (b : Bounds need conv)
    (name : String) :
    Except (List Refusal) Code :=
  let site := if available.contains p.site then [] else [.siteUnavailable p.site]
  match p.code? l name with
  | .error r => .error (site ++ [r])
  | .ok code =>
    let assurance :=
      match Assurance.check claims (p.requirements req l b code) with
      | .met => []
      | .unmet failing => failing.map .unmetAssurance
    match site ++ assurance with
    | [] => .ok code
    | refusals => .error refusals

/-- A plan passes the check with the function `code` exactly when `code` is the function
generated for it, its site is available and the claims meet its requirements about `code`. -/
theorem Plan.check_ok_iff {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
    {b : Bounds need conv} {name : String} {code : Code} :
    Plan.check req claims available p l b name = .ok code ↔
      p.code? l name = .ok code ∧ p.site ∈ available ∧
        Assurance.check claims (p.requirements req l b code) = .met := by
  unfold Plan.check
  cases hcode : p.code? l name with
  | error r => simp
  | ok c =>
    by_cases hs : p.site ∈ available
    · cases hc : Assurance.check claims (p.requirements req l b c) with
      | met =>
        simp only [List.contains_eq_mem, hs, decide_true, ↓reduceIte, hc, List.nil_append,
          Except.ok.injEq, true_and]
        exact ⟨fun h => ⟨h, h ▸ hc⟩, fun h => h.1⟩
      | unmet f =>
        have hne := (Assurance.check_unmet_iff.1 hc).2
        cases f with
        | nil => exact absurd rfl hne
        | cons r rs =>
          simp only [List.contains_eq_mem, hs, decide_true, ↓reduceIte, hc, List.nil_append,
            List.map_cons, true_and, reduceCtorEq, false_iff, not_and]
          intro h hmet
          cases h
          rw [hc] at hmet
          cases hmet
    · simp [hs]

/-- The name of a generated function is one that the printers may emit. -/
theorem Plan.code?_valid {p : Plan m need} {l : Lowering conv p.chosen.impl.impl} {name : String}
    {code : Code} (h : p.code? l name = .ok code) : Target.validName name = true := by
  unfold Plan.code? at h
  split at h
  · assumption
  · cases h

/-- A generated function comes from the checked translation of the lowering's model. -/
theorem Plan.code?_checked {p : Plan m need} {l : Lowering conv p.chosen.impl.impl} {name : String}
    {code : Code} (h : p.code? l name = .ok code) :
    ∃ program, l.model.toChecked = .ok program ∧
      match code with
      | .rust f => program.toRust? name = .ok f
      | .wgsl f => program.toWgsl? name = .ok f := by
  unfold Plan.code? at h
  split at h
  · split at h
    · next program hc =>
      refine ⟨program, hc, ?_⟩
      split at h
      · split at h
        · next f hf => cases h; exact hf
        · cases h
      · split at h
        · next f hf => cases h; exact hf
        · cases h
    · cases h
  · cases h

/-- The parameter names of a model with a checked program are distinct. -/
theorem checked_params_nodup {md : Frontend.Model} {program : Ir.Program}
    (h : md.toChecked = .ok program) : md.params.Nodup := by
  have h := Frontend.Model.toChecked_toProgram h
  unfold Frontend.Model.toProgram at h
  split at h
  · assumption
  · cases h

/-- Arguments inside the intervals are, as an assignment of distinct parameter names, in the
range that puts each interval on the parameter at its position. -/
theorem assignment_holds :
    ∀ {params : List String} {intervals : List Assurance.Interval} {ws : List (BitVec 32)},
      params.Nodup → Within intervals ws →
      (Assurance.Domain.mk (params.zip intervals)).Holds (assignment params ws)
  | [], _, _, _, _ => fun p hp => by simp at hp
  | _ :: _, [], _, _, _ => fun p hp => by simp at hp
  | _ :: _, _ :: _, [], _, h => h.elim
  | n :: ns, i :: is, w :: ws, hn, h => fun p hp => by
    rw [List.nodup_cons] at hn
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simpa [assignment, List.lookup] using h.1
    · have hne : (p.1 == n) = false := by
        have hmem : p.1 ∈ ns := (List.of_mem_zip (a := p.1) (b := p.2) hp).1
        exact beq_false_of_ne fun heq => hn.1 (heq ▸ hmem)
      have := assignment_holds hn.2 h.2 p hp
      simpa [assignment, List.lookup, hne] using this

/-- **The claim that lets a plan pass is about the code that is returned.** When a plan
passes the check with the function `code`, a claim at hand has the claim id that the
plan states, is about `code` at the plan's site (the subject that the check
computed), reaches the level asked without resting on an assumption, is `proven` or `tested`
(so neither `assumed`, `unknown` nor `refuted`), and states a range that the asked one is
inside by the assurance model's test, and that therefore contains, under the parameter names
of the lowered model, the arguments that the convention passes for every input the use
supplies. -/
theorem Plan.check_evidence {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
    {b : Bounds need conv} {name : String} {code : Code}
    (h : Plan.check req claims available p l b name = .ok code) :
    ∃ claim ∈ claims, claim.id = p.claim ∧
      claim.subject = some (subject p.site code.print) ∧
      req.evidence.toStatus ≤ claim.status ∧ claim.carried = [] ∧
      (claim.status = .proven ∨ claim.status = .tested) ∧
      ∃ E, claim.domain = some E ∧ (l.range b.intervals).sub E = true ∧
        ∀ x : need.interface.ρ, need.space (need.interface.readIn x) →
          E.Holds (assignment l.model.params (conv.args x)) := by
  obtain ⟨hcode, _, hmet⟩ := Plan.check_ok_iff.1 h
  have hsat : (p.claimRequirement req l b code).Satisfied claims :=
    Assurance.check_met_iff.1 hmet _ (List.mem_cons_self ..)
  obtain ⟨⟨c, hc, ⟨hreads, hcov⟩, hgood, _⟩, _⟩ := hsat
  obtain ⟨program, hprogram, _⟩ := Plan.code?_checked hcode
  have hlevel : req.evidence.toStatus ≤ c.status := hgood.1
  have hstatus : c.status = .proven ∨ c.status = .tested := by
    revert hlevel
    generalize req.evidence = lv
    generalize c.status = st
    cases lv <;> cases st <;> decide
  cases hd : c.domain with
  | none => simp [Assurance.Requirement.covers, Plan.claimRequirement, hd] at hcov
  | some E =>
    have hsub : (l.range b.intervals).sub E = true := by
      simpa [Assurance.Requirement.covers, Plan.claimRequirement, hd] using hcov
    exact ⟨c, hc, hreads.1, hreads.2, hlevel, hgood.2, hstatus, E, hd, hsub, fun x hx =>
      Assurance.Domain.sub_sound hsub _
        (assignment_holds (checked_params_nodup hprogram) (b.inside x hx))⟩

/-- The subject `s` begins with the name of `site`, as a subject of generated code at that
site does. -/
def aboutSite (site : Site) (s : String) : Bool :=
  (siteName site ++ ": ").toList.isPrefixOf s.toList

theorem aboutSite_subject (site : Site) (code : String) :
    aboutSite site (subject site code) = true := by
  unfold aboutSite subject
  rw [List.isPrefixOf_iff_prefix, String.toList_append (s := siteName site ++ ": ")]
  exact List.prefix_append _ _

/-- **The test of a claim that does not depend on the printed text.** The claim has the claim id
that the plan states, a subject that begins with the plan's site, a status at the
level asked, no assumption that it rests on, and a range that the asked one is inside. It is
what `Plan.check` requires of the claim, but for the text of the function in the subject. -/
def Plan.admits (req : Request) (p : Plan m need) (l : Lowering conv p.chosen.impl.impl)
    (b : Bounds need conv) (claim : Assurance.Claim) : Bool :=
  claim.id == p.claim && claim.subject.any (aboutSite p.site) &&
    req.evidence.satisfiedBy claim.status && claim.carried.isEmpty &&
    match claim.domain with
    | some E => (l.range b.intervals).sub E
    | none => false

/-- A plan passes the check only with a claim at hand that the test admits. -/
theorem Plan.check_admits {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
    {b : Bounds need conv} {name : String} {code : Code}
    (h : Plan.check req claims available p l b name = .ok code) :
    ∃ claim ∈ claims, p.admits req l b claim = true := by
  obtain ⟨c, hc, hid, hsubj, hlevel, hcar, _, E, hE, hsub, _⟩ := Plan.check_evidence h
  refine ⟨c, hc, ?_⟩
  have hl : req.evidence.satisfiedBy c.status = true := (Level.satisfiedBy_iff _ _).2 hlevel
  simp [Plan.admits, hid, hsubj, aboutSite_subject, hl, hcar, hE, hsub]

/-- **A plan is refused when the test admits no claim at hand**, for every list of sites and
every name: whatever text the printer gives, no function is returned. -/
theorem Plan.check_refused {req : Request} {claims : List Assurance.Claim} {p : Plan m need}
    {l : Lowering conv p.chosen.impl.impl} {b : Bounds need conv}
    (h : ∀ claim ∈ claims, p.admits req l b claim = false) (available : List Site)
    (name : String) (code : Code) : Plan.check req claims available p l b name ≠ .ok code :=
  fun hok => by
    obtain ⟨c, hc, hadm⟩ := Plan.check_admits hok
    rw [h c hc] at hadm
    cases hadm

/-- A plan passes the check only when the claims satisfy every further requirement of the
request, by the assurance model. -/
theorem Plan.check_further {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
    {b : Bounds need conv} {name : String} {code : Code}
    (h : Plan.check req claims available p l b name = .ok code) :
    ∀ f ∈ req.further, f.requirement.Satisfied claims := fun _ hf =>
  Assurance.check_met_iff.1 (Plan.check_ok_iff.1 h).2.2 _
    (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))

/-- **A plan is refused when a further requirement of the request does not hold of the
claims**, by the assurance model's own test, for every list of sites and every name. -/
theorem Plan.check_refused_further {req : Request} {claims : List Assurance.Claim}
    {p : Plan m need} {l : Lowering conv p.chosen.impl.impl} {b : Bounds need conv} {f : Further}
    (hf : f ∈ req.further) (h : f.requirement.holds claims = false) (available : List Site)
    (name : String) (code : Code) : Plan.check req claims available p l b name ≠ .ok code :=
  fun hok => by
    have := (Assurance.Requirement.holds_iff claims f.requirement).2 (Plan.check_further hok f hf)
    rw [h] at this
    cases this

/-- A plan whose site is not available is refused, whatever the claims and the name. -/
theorem Plan.check_refused_site {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : Plan m need} (l : Lowering conv p.chosen.impl.impl)
    (b : Bounds need conv) (h : p.site ∉ available) (name : String) (code : Code) :
    Plan.check req claims available p l b name ≠ .ok code :=
  fun hok => h (Plan.check_ok_iff.1 hok).2.1

/-- The Rust function of a plan that passes the check, when the plan's site is Rust. -/
def Plan.toRust? (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : Plan m need) (l : Lowering conv p.chosen.impl.impl) (b : Bounds need conv)
    (name : String) :
    Except (List Refusal) Rust.U32FnDef :=
  match Plan.check req claims available p l b name with
  | .error refusals => .error refusals
  | .ok (.rust f) => .ok f
  | .ok (.wgsl _) => .error [.siteMismatch .wgsl .rust]

/-- The WGSL function of a plan that passes the check, when the plan's site is WGSL. -/
def Plan.toWgsl? (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : Plan m need) (l : Lowering conv p.chosen.impl.impl) (b : Bounds need conv)
    (name : String) :
    Except (List Refusal) Wgsl.U32FnDef :=
  match Plan.check req claims available p l b name with
  | .error refusals => .error refusals
  | .ok (.wgsl f) => .ok f
  | .ok (.rust _) => .error [.siteMismatch .rust .wgsl]

/-- The value read from the frontend model's result relates to the model's value as the need
requires. -/
theorem Lowering.meets (p : Plan m need) (l : Lowering conv p.chosen.impl.impl)
    (x : need.interface.ρ)
    (hx : need.space (need.interface.readIn x)) :
    need.accuracy.Holds (m (need.interface.readIn x))
      (need.interface.readOut (conv.read (l.model.denote (conv.args x)))) := by
  rw [l.agrees x]
  exact p.meets x hx

section Generated

variable {req : Request} {claims : List Assurance.Claim} {available : List Site}
  {p : Plan m need} {l : Lowering conv p.chosen.impl.impl} {b : Bounds need conv} {name : String}

/-- No code without the check: a Rust function is returned only as the function with which
the plan passed the check. -/
theorem Plan.toRust?_checked {f : Rust.U32FnDef}
    (h : Plan.toRust? req claims available p l b name = .ok f) :
    Plan.check req claims available p l b name = .ok (.rust f) := by
  unfold Plan.toRust? at h
  split at h
  · cases h
  · next heq => cases h; exact heq
  · cases h

/-- No code without the check: a WGSL function is returned only as the function with which
the plan passed the check. -/
theorem Plan.toWgsl?_checked {f : Wgsl.U32FnDef}
    (h : Plan.toWgsl? req claims available p l b name = .ok f) :
    Plan.check req claims available p l b name = .ok (.wgsl f) := by
  unfold Plan.toWgsl? at h
  split at h
  · cases h
  · next heq => cases h; exact heq
  · cases h

/-- **The generated Rust function meets the need.** On the arguments, by the caller's
convention, of every representation of an input the use supplies, it returns a word, and the
value read from that word, by the convention and then by the need's interface, relates to
the model's value as the need requires. -/
theorem Plan.toRust?_meets {f : Rust.U32FnDef}
    (h : Plan.toRust? req claims available p l b name = .ok f) (x : need.interface.ρ)
    (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) := by
  obtain ⟨program, hc, hf⟩ :=
    Plan.code?_checked (Plan.check_ok_iff.1 (Plan.toRust?_checked h)).1
  exact ⟨_, Frontend.Model.toRust_eval name hc hf (conv.args x) (l.arity x), l.meets p x hx⟩

/-- **The generated WGSL function meets the need.** As `Plan.toRust?_meets`. -/
theorem Plan.toWgsl?_meets {f : Wgsl.U32FnDef}
    (h : Plan.toWgsl? req claims available p l b name = .ok f) (x : need.interface.ρ)
    (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) := by
  obtain ⟨program, hc, hf⟩ :=
    Plan.code?_checked (Plan.check_ok_iff.1 (Plan.toWgsl?_checked h)).1
  exact ⟨_, Frontend.Model.toWgsl_eval name hc hf (conv.args x) (l.arity x), l.meets p x hx⟩

/-- **The name of a returned Rust function.** It is the name asked, and a name that the
printers may emit. -/
theorem Plan.toRust?_name {f : Rust.U32FnDef}
    (h : Plan.toRust? req claims available p l b name = .ok f) :
    f.name = name ∧ Target.validName f.name = true := by
  have hcode := (Plan.check_ok_iff.1 (Plan.toRust?_checked h)).1
  obtain ⟨program, _, hf⟩ := Plan.code?_checked hcode
  have hname : f.name = name := by
    unfold Ir.Program.toRust? at hf
    replace hf := (Target.checkName_eq_ok.1 hf).2
    by_cases hchk : program.checked = true
    · simp only [hchk, ↓reduceIte, Except.ok.injEq] at hf
      rw [← hf]
      rfl
    · simp [hchk] at hf
  exact ⟨hname, hname ▸ Plan.code?_valid hcode⟩

/-- **The name of a returned WGSL function.** As `Plan.toRust?_name`. -/
theorem Plan.toWgsl?_name {f : Wgsl.U32FnDef}
    (h : Plan.toWgsl? req claims available p l b name = .ok f) :
    f.name = name ∧ Target.validName f.name = true := by
  have hcode := (Plan.check_ok_iff.1 (Plan.toWgsl?_checked h)).1
  obtain ⟨program, _, hf⟩ := Plan.code?_checked hcode
  have hname : f.name = name := by
    unfold Ir.Program.toWgsl? at hf
    replace hf := (Target.checkName_eq_ok.1 hf).2
    by_cases hchk : program.checked = true
    · simp only [hchk, ↓reduceIte, Except.ok.injEq] at hf
      rw [← hf]
      rfl
    · simp [hchk] at hf
  exact ⟨hname, hname ▸ Plan.code?_valid hcode⟩

/-- **A name that the printers may not emit gives no code**, whatever the plan, the claims
and the sites: the check refuses, with `invalidName` among its refusals. -/
theorem Plan.check_invalidName (req : Request) (claims : List Assurance.Claim)
    (available : List Site) (p : Plan m need) (l : Lowering conv p.chosen.impl.impl)
    (b : Bounds need conv) {name : String} (h : Target.validName name = false) :
    ∃ refusals, Plan.check req claims available p l b name = .error refusals ∧
      Refusal.invalidName name ∈ refusals := by
  have hcode : p.code? l name = .error (.invalidName name) := by
    unfold Plan.code?
    rw [h]
    rfl
  unfold Plan.check
  rw [hcode]
  exact ⟨_, rfl, by simp⟩

/-- Code for a target that is not the plan's site is refused: a plan that passes the check
with a WGSL function gives no Rust function. -/
theorem Plan.toRust?_wgsl {g : Wgsl.U32FnDef}
    (h : Plan.check req claims available p l b name = .ok (.wgsl g)) :
    Plan.toRust? req claims available p l b name = .error [.siteMismatch .wgsl .rust] := by
  unfold Plan.toRust?
  rw [h]

/-- Code for a target that is not the plan's site is refused: a plan that passes the check
with a Rust function gives no WGSL function. -/
theorem Plan.toWgsl?_rust {g : Rust.U32FnDef}
    (h : Plan.check req claims available p l b name = .ok (.rust g)) :
    Plan.toWgsl? req claims available p l b name = .error [.siteMismatch .rust .wgsl] := by
  unfold Plan.toWgsl?
  rw [h]

end Generated

end Evidentc.Realization
