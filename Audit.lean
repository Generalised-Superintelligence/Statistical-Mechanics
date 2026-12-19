import Dipolar
import Thermal
import Lattice
import Continuum
import Lean.Util.CollectAxioms

/-!
# Audit the imports and axiom dependencies of the four libraries

Run after `lake build` with `lake env lean Audit.lean`. This inspects the
imported declarations, including private helpers. A successful check says
nothing about whether the statements exhaust the claims in a paper.
-/

open Lean

run_cmd do
  let env ← getEnv
  let roots := #[`Dipolar, `Thermal, `Lattice, `Continuum]
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for root in roots do
    let mut count := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      unless root.isPrefixOf mod do continue
      IO.println s!"MODULE {mod}"
      for c in data.constants do
        match c with
        | .axiomInfo _ => throwError "Project axiom {c.name} in {mod}"
        | .thmInfo _ =>
          let axioms ← collectAxioms c.name
          for ax in axioms do
            unless permitted.contains ax do
              throwError "{c.name} depends on {ax}"
          unless c.name.isInternal || isPrivateName c.name do
            IO.println s!"THEOREM {mod} {c.name}"
            count := count + 1
        | _ => pure ()
    if count == 0 then throwError "No public theorem found in {root}"
    IO.println s!"PUBLIC {root} {count}"
