import Concrete

/-! The checker library `Concrete` imports no Caliper module, directly or transitively. -/

run_cmd do
  let mods := (← Lean.getEnv).header.moduleNames.filter fun m =>
    let r := m.getRoot
    r == `Caliper || r == `ConcreteCaliper || r == `ConcreteCaliperTest
  unless mods.isEmpty do throwError "`Concrete` imports {mods}"
