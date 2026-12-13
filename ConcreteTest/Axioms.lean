import Concrete
import ConcreteTest.Basic
import ConcreteTest.Vectors
import ConcreteTest.Limits
import ConcreteTest.Witness
import ConcreteTest.Shapes
import ConcreteTest.Stated

/-! Every declaration of the library and its tests uses only `propext`, `Classical.choice` and
`Quot.sound`: no `sorryAx`, and no `Lean.ofReduceBool` or other axiom added by evaluating code. -/

namespace ConcreteTest.Axioms

open Lean Elab Command

elab "#check_axioms" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut bad : Array MessageData := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Concrete).isPrefixOf mod || (`ConcreteTest).isPrefixOf mod do continue
    for name in data.constNames do
      count := count + 1
      for ax in ← liftCoreM (collectAxioms name) do
        unless Concrete.Check.allowedAxioms.contains ax do
          bad := bad.push m!"`{name}` uses `{ax}`"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  if count < 1000 then throwError "only {count} declarations found"

#check_axioms

/-- info: 'Concrete.sha3_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Concrete.sha3_eq_spec

end ConcreteTest.Axioms
