import Evidentc.Realization.Evidence.Strict
import Evidentc.Realization.Evidence.Examples

/-!
# Examples of the strict outcome (research prototype)

Controls of `Strict` on the fixture of `Examples`: the good file of `direct` in Rust, whose
`program_sha256` note is `0f`, derived by `deriveClaims` and read under a build list. The file
is a fixture; nothing is run. Each `#guard` runs compiled code: a test of these inputs, not a
theorem.

1. `0f` listed `separate`: both strict claims `tested`, and equal to the claims of
   `deriveClaims`;
2. `0f` listed `data` with a source: `tested`;
3. `0f` not listed (empty list, or another digest listed): `unknown`, with the reason;
4. `0f` listed `data ""`: `unknown`, with the reason;
5. on the same file, `deriveClaims` itself still gives `tested`;
6. a failure stays a refutation under every list.
-/

namespace Evidentc.Realization.Evidence.ExamplesStrict

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
  Evidentc.Realization.Evidence Evidentc.Realization.Evidence.Examples

/-- The strict claims of one file under the build list `builds`, or none. -/
def strictOf (builds : BuildList) (file : String) : List Assurance.Claim :=
  match derivedOf [runOf file] with
  | .ok d => d.strictClaims builds
  | .error _ => []

def strictStatuses (builds : BuildList) (file : String) : List Assurance.Status :=
  (strictOf builds file).map (·.status)

/-- The evidence of the first strict claim. -/
def strictSaid (builds : BuildList) (file : String) : String :=
  ((strictOf builds file).head?.map (·.evidence)).getD ""

def listedSeparate : BuildList := [("0f", .separate)]
def listedData : BuildList := [("0f", .data "Lean evaluation of the contract")]
def listedOther : BuildList := [("1e", .separate)]
def listedEmptySource : BuildList := [("0f", .data "")]

-- 1. listed `separate`: tested, and the very claims of `deriveClaims`.
#guard strictStatuses listedSeparate goodFile == [.tested, .tested]
#guard strictOf listedSeparate goodFile == claimsOf goodFile
-- 2. listed `data` with a source.
#guard strictStatuses listedData goodFile == [.tested, .tested]
-- 3. not listed.
#guard strictStatuses [] goodFile == [.unknown, .unknown]
#guard strictSaid [] goodFile ==
  "not compared apart: the program 0f is not in the issuer's build list"
#guard strictStatuses listedOther goodFile == [.unknown, .unknown]
-- 4. listed `data ""`.
#guard strictStatuses listedEmptySource goodFile == [.unknown, .unknown]
#guard strictSaid listedEmptySource goodFile ==
  "not compared apart: the program 0f is listed as data without a source"
-- 5. the existing derivation on the same file is unchanged.
#guard statuses goodFile == [.tested, .tested]
-- 6. a failure is a refutation whatever the list.
#guard strictStatuses [] failFile == [.refuted, .refuted]
#guard strictStatuses listedSeparate failFile == [.refuted, .refuted]

end Evidentc.Realization.Evidence.ExamplesStrict
