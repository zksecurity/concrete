import Lake
open Lake DSL

package concrete where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "master"

/-- Concrete trees and numbers. -/
@[default_target]
lean_lib Concrete

/-- Tests. -/
lean_lib ConcreteTest
