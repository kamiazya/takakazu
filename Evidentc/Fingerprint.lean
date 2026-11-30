import Evidentc.Sha256
import Evidentc.Json

/-!
# Layer fingerprints

A generator splits what determines its output into layers, for example the model, the
contract and the mapping to target code. Each layer has a canonical text, which the
generator defines, and its fingerprint is the SHA-256 of that text. A change that should
touch one layer can then be checked to leave the other fingerprints unchanged.

Equal fingerprints are read as equal texts; a SHA-256 collision is not ruled out. What a
layer's text covers, and so what its fingerprint can detect, is up to the generator: the
`source` field says where the text comes from.
-/

namespace Evidentc

structure Layer where
  name : String
  /-- The canonical text. `printLayerText` prints it, so that the fingerprint can be
  recomputed outside Lean. -/
  text : String
  /-- Where the text comes from, for the manifest. -/
  source : String

/-- Lowercase hex SHA-256 of the layer's text. -/
def Layer.sha256 (l : Layer) : String := Sha256.hex l.text

/-- `(name, fingerprint)` for each layer, in order. -/
def fingerprints (ls : List Layer) : List (String × String) :=
  ls.map fun l => (l.name, l.sha256)

/-- Prints one `name fingerprint` line per layer. -/
def printFingerprints (fs : List (String × String)) : IO UInt32 := do
  for (n, h) in fs do IO.println s!"{n} {h}"
  pure 0

/-- Prints the canonical text of layer `name`, without a trailing newline. -/
def printLayerText (ls : List Layer) (name : String) : IO UInt32 := do
  let some l := ls.find? (·.name == name) | throw (IO.userError s!"no layer {name}")
  IO.print l.text
  pure 0

/-- The layers as a multi-line JSON object at nesting depth `depth`: one member per layer,
`"name": {"sha256": ..., "source": ...}`. -/
def layersJson (depth : Nat) (ls : List Layer) : String :=
  Json.objectLines depth (ls.map fun l =>
    (l.name, Json.inlineObject [("sha256", Json.str l.sha256), ("source", Json.str l.source)]))

end Evidentc
