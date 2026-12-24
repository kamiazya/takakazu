import Evidentc.Frontend.Reify
import Evidentc.Realization.Evidence.Gate

/-!
Reads two results of the tool, `rs.txt` and `wgsl.txt` beside this file, with the command
`#generate_with_evidence`, for `mix3`. The model is the program itself: what is tried here is
whether the results are read, not what the function is for. It also prints the digests of the texts
that the library prints for the two example functions, which `check.sh` compares with the files.
-/

open Evidentc Evidentc.Realization Evident.Computation Evident.Verification

namespace Read

def xorshift32 (state : BitVec 32) : BitVec 32 :=
  let a := state ^^^ (state <<< 13)
  let b := a ^^^ (a >>> 17)
  b ^^^ (b <<< 5)

def mix3 (a b c : BitVec 32) : BitVec 32 := (a ^^^ (b >>> 7)) * 2654435769 - c

model_frontend xorshiftProgram from xorshift32
model_frontend mixProgram from mix3

/-- The text that the library prints for a program at a site. -/
def text (program : Frontend.Model) (name : String) (s : Site) : String :=
  let printed := do
    let checked ← program.toChecked
    match s with
    | .rust => return (← checked.toRust? name).print
    | .wgsl => return (← checked.toWgsl? name).print
  match printed with
  | .ok t => t
  | .error e => e

/-- One line for each example text: the file that holds it, and the digest of what is printed. -/
def texts : List String :=
  [(xorshiftProgram, "xorshift32_step"), (mixProgram, "mix3")].flatMap fun (program, name) =>
    [((.rust : Site), "rs"), (.wgsl, "wgsl")].map fun (s, extension) =>
      s!"text {name}.{extension}: {Sha256.hex (text program name s)}"

/-! ## The offer of `mix3` -/

abbrev Input := BitVec 32 × BitVec 32 × BitVec 32

def value (p : Input) : Nat := (mix3 p.1 p.2.1 p.2.2).toNat

def interface : Interface Input := ⟨Input, BitVec 32, id, BitVec.toNat⟩

def convention : Convention interface := ⟨fun p => [p.1, p.2.1, p.2.2], id⟩

def range : List Assurance.Interval := [⟨3, 1000⟩, ⟨0, 4294967295⟩, ⟨7, 70000⟩]

def need : Need Site Input :=
  ⟨interface, fun p => Within range [p.1, p.2.1, p.2.2], .exact, fun _ => true⟩

def offer (s : Site) : Offer value need convention where
  impl := ⟨fun p => mixProgram.denote [p.1, p.2.1, p.2.2], "mix3"⟩
  lowering := ⟨mixProgram, fun _ => rfl, fun _ => rfl⟩
  site := s
  entries := [{
    contract := ⟨fun _ => True, .exact⟩
    fit := .fits ⟨fun _ _ => trivial, rfl, rfl⟩
    proof := some ⟨fun p _ => ⟨p, rfl⟩,
      fun p _ => congrArg BitVec.toNat (mixProgram.denote_eq p.1 p.2.1 p.2.2)⟩
    claim := "mix3.exact" }]
  label := "mix3"

def input (s : Site) (claims : List Assurance.Claim) : GenerationInput value need convention where
  request := ⟨.tested, []⟩
  range := ⟨range, fun _ h => h, fun p _ => ⟨p, rfl⟩, some ⟨fun _ h => h⟩⟩
  claims := claims
  available := [.rust, .wgsl]
  name := "mix3"
  quality := { hard := [], objectives := [], tie := .refuse }
  profile := []
  offers := [offer s]

/-! ## The runs -/

def environment : Site → String
  | .rust => "rust, Cpu"
  | .wgsl => "wgsl, Vulkan, Cpu"

/-- The digest of `mix3_reference.rs`, written down here and not taken from the results. -/
def reference : String := "996be5800704d04074f8e3ecdd7a2b91707acd2813216d38814aeba31fd55f1a"

def submission (s : Site) (file : String) : Evidence.Submission where
  references := [("mix3.exact", [reference])]
  environments := fun s => [environment s]
  runs := [{ offer := (offer s).candidateId, entry := "mix3.exact",
             environment := environment s, file }]
  refuted := []

/-- What the library derives from a result, or why there is nothing. -/
def claims (s : Site) (file : String) : Except String (List Assurance.Claim) :=
  let given := submission s file
  match Evidence.deriveClaims (input s []) given.references given.environments given.runs with
  | .ok d => .ok d.claims
  | .error rs => .error (Evidence.EvidenceRefusal.derivation rs).text

def job (s : Site) (file : String) : Evidence.Job value need convention where
  input := input s ((claims s file).toOption.getD [])
  submission := submission s file

def rsFile := include_str "rs.txt"
def wgslFile := include_str "wgsl.txt"
def rust := job .rust rsFile
def wgsl := job .wgsl wgslFile

/-- The command does not say why it refuses. -/
def why (s : Site) (file : String) : String :=
  match claims s file with
  | .ok cs => "; ".intercalate (cs.map (·.scope))
  | .error e => e

end Read

#eval Read.texts.forM IO.println
#eval IO.println s!"rust: {Read.why .rust Read.rsFile}"
#eval IO.println s!"wgsl: {Read.why .wgsl Read.wgslFile}"

#generate_with_evidence Read.rust
#generate_with_evidence Read.wgsl
