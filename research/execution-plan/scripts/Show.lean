import Fixtures.Pipe
import Lean
open Lean Meta
#eval show Lean.Meta.MetaM Unit from do
  for n in [``Pipe.normalize, ``Pipe.validate, ``Pipe.kernel] do
    let some ci := (← getEnv).find? n | pure ()
    IO.println s!"{n}: {ci.value!}"
