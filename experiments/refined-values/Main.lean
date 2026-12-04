import RefinedValues
import Evidentc
open RefinedValues Evidentc OverflowPolicy
def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust"] => IO.println ("\n\n".intercalate (arrayFns.map (fun (n, p) => (rustArrayOf n p).print))); pure 0
  | ["wesl"] => IO.println ("\n\n".intercalate (arrayFns.map (fun (n, p) => (wgslArrayOf n p).print))); pure 0
  | ["cost"] => IO.println (Cost.manifestMember 0 (arrayFns.map (fun (n, p) => Cost.ofRustArray (rustArrayOf n p))) (arrayFns.map (fun (n, p) => Cost.ofWgslArray (wgslArrayOf n p)))); pure 0
  | _ => pure 2
