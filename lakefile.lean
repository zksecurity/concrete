import Lake
open Lake DSL

package concrete where
  -- Mathlib is a module-system library; Concrete's files are not.
  allowNonModules := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require Wychelean from git "https://github.com/rozbb/wychelean" @ "ec2ac4d18d2969f19f22291020f9e5552bd1e6d1"
-- Caliper is pinned to the same Lean and Mathlib; declared before Mathlib so that Mathlib's pin
-- stays authoritative (Lake resolves in reverse order).
require caliper from git "https://github.com/zksecurity/caliper" @ "65bad8595d956f2674772ce6bb68b72baa99ed1e"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

/-- Concrete trees and numbers. -/
@[default_target]
lean_lib Concrete

/-- Tests. -/
lean_lib ConcreteTest

/-- The Caliper bridge: Caliper programs as Concrete trees, named programs. Imports `Caliper`;
`Concrete` does not import it. -/
lean_lib ConcreteCaliper

/-- The bridge's examples and tests. -/
lean_lib ConcreteCaliperTest
