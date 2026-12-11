import Concrete.Check

/-! Tests: numbers, composition and the literal check. -/

namespace ConcreteTest

open Concrete

/-! Numbers. -/

example : natBytes 0 = [] := by decide
example : natBytes 256 = [0, 1] := by decide

/-- `m` is a proper factor of `1000003 * 999983`. -/
def HasFactor (m : Nat) : Prop := 1 < m ∧ m < 1000003 * 999983 ∧ (1000003 * 999983) % m = 0

/-- A proper factor with digest `D`. -/
def FactorClaim : Nat → Prop := ClaimNat HasFactor

theorem factor_digest : ConcreteNat 1000003
    0xe1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839 := by decide +kernel

theorem factor : FactorClaim
    0xe1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839 :=
  ⟨1000003, by unfold HasFactor; decide, factor_digest⟩

/-- info: accepted: `ConcreteTest.factor` commits to 0xe1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839; witness 1000003 -/
#guard_msgs in
#check_claim factor : FactorClaim

/-! Trees and composition. -/

def part : Tree := .node [.leaf [1, 2, 3], .leaf [4]]

theorem part_concrete : ConcreteTree part
    0xd774f3f2011007570c6d28e6ee41a02d1c699f8a409da07feadd784f944dadd0 := by decide +kernel

/-- `part` is concrete; trees containing it reuse its digest. -/
instance : Concrete part := ⟨_, part_concrete⟩

/-- A tree built from parts. It is an `abbrev`, so that instance search sees its shape. -/
abbrev whole : Tree := .node [part, .leaf [5], part, Tree.ofNat 1000003]

/-- From the instances: `part` is not hashed again. -/
theorem whole_composed : ConcreteTree whole
    0x3de4cde83e1f789865d0a6726831a1069ab68ed3d7ddf96073ed3daf882f7237 :=
  ConcreteTree.of_instance whole (by decide +kernel)

/-- From the digests of the children, stated explicitly. -/
theorem whole_explicit : ConcreteTree whole
    0x3de4cde83e1f789865d0a6726831a1069ab68ed3d7ddf96073ed3daf882f7237 :=
  ConcreteTree.node
    (.cons part_concrete (.cons rfl (.cons part_concrete (.cons rfl .nil))))
    (by decide +kernel)

theorem whole_direct : ConcreteTree whole
    0x3de4cde83e1f789865d0a6726831a1069ab68ed3d7ddf96073ed3daf882f7237 := by decide +kernel

/-! Rejected claims. -/

def hardBit : Bool :=
  let rec work : Nat → Bool
    | 0 => true
    | n + 1 => work n && work n
  work 1000

/-- A digest that is not a numeral: the kernel accepts the theorem, the check does not. -/
def symbolic : Nat :=
  if hardBit then 0xe1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839
  else 0xe1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839

theorem factorSymbolic : FactorClaim symbolic := by
  have : symbolic =
      0xe1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839 := by
    unfold symbolic; split <;> rfl
  rw [this]; exact factor

/-- error: the digest in `ConcreteTest.factorSymbolic` is not a numeral:
  symbolic -/
#guard_msgs in
#check_claim factorSymbolic : FactorClaim

/-- A claim about a different property. -/
def SelfClaim : Nat → Prop := ClaimNat (fun m => m = 1000003)

theorem self : SelfClaim
    0xe1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839 :=
  ⟨1000003, rfl, by decide +kernel⟩

/-- error: `ConcreteTest.self` does not prove the expected claim:
  SelfClaim 102178693752656498536310816066277983738366884439663143748909570233255299725369 -/
#guard_msgs in
#check_claim self : FactorClaim

end ConcreteTest
