import Lake
open Lake DSL

package concrete where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- Concrete trees and numbers. -/
@[default_target]
lean_lib Concrete

/-- Tests. -/
lean_lib ConcreteTest
