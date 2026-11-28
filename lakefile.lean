import Lake
open Lake DSL

package concrete where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require Wychelean from git "https://github.com/rozbb/wychelean" @ "ec2ac4d18d2969f19f22291020f9e5552bd1e6d1"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "master"

/-- Concrete trees and numbers. -/
@[default_target]
lean_lib Concrete

/-- Tests. -/
lean_lib ConcreteTest
