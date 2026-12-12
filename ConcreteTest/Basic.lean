import Concrete.Check

/-! Tests: claims, composition and the numeral check. -/

namespace ConcreteTest

open Concrete

/-- A number below `2 ^ 32` as a leaf: its 4 bytes, highest first. Larger numbers wrap, so a
claim about `num m` also states `m < 2 ^ 32`. -/
def num (n : Nat) : Tree := .leaf (beBytes 4 n)

/-- `m` is a proper factor of `1000003 * 999983`. -/
def HasFactor (m : Nat) : Prop := 1 < m ∧ m < 1000003 * 999983 ∧ (1000003 * 999983) % m = 0

/-- A leaf holding a proper factor, with digest `D`. -/
def FactorClaim (D : Nat) : Prop :=
  ∃ t, (∃ m, t = num m ∧ m < 2 ^ 32 ∧ HasFactor m) ∧ ConcreteTree t D

theorem factor_digest : ConcreteTree (num 1000003)
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 := by decide +kernel

theorem factor : FactorClaim
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨witness% num 1000003, ⟨1000003, rfl, by decide, by unfold HasFactor; decide⟩, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.factor` commits to 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2; witness of 1 distinct nodes, 1 leaves -/
#guard_msgs in
#check_claim factor : FactorClaim

/-! Composition: a named witness is hashed once, and trees containing it reuse its digest. -/

def part : Tree := witness% .node [.leaf [1, 2, 3], .leaf [4]]

/-- info: `ConcreteTest.part` is a named witness with digest 0x88d7bebba467665f46c01e6fd165bb1795b190fc81be1852b39f6a1ad56cb1da -/
#guard_msgs in
concrete_witness part

/-- `part` twice: its digest comes from `part.digest`, not from hashing it again. -/
def whole : Tree := .node [part, witness% .leaf [5], part]

/-- info: `ConcreteTest.whole` is a named witness with digest 0x46ea3822c605a69bbcd66180ee22de9cf68734202da112cc5fe92130a53c1ec7 -/
#guard_msgs in
concrete_witness whole

/-- From the digests of the children, stated explicitly. -/
theorem whole_explicit : whole.digest? =
    some 0x46ea3822c605a69bbcd66180ee22de9cf68734202da112cc5fe92130a53c1ec7 :=
  Tree.digest?_of_children
    (Tree.digests?_cons part.digest (Tree.digests?_cons
      (show (witness% .leaf [5]).digest? = some 0x64708182c034799f329b338b1064f39500afb9e217f1795dac5b62246caec90e by decide +kernel)
      (Tree.digests?_cons part.digest Tree.digests?_nil)))
    (by decide +kernel)

/-- By the kernel evaluating the whole digest. -/
theorem whole_direct : whole.digest? =
    some 0x46ea3822c605a69bbcd66180ee22de9cf68734202da112cc5fe92130a53c1ec7 := by decide +kernel

/-! The gate and the length cap. -/

example : ¬ Typical (2 ^ 128 - 1) := by decide
example : Typical (2 ^ 128) := by decide

/-- A payload of `2 ^ 64` bytes or more has no digest, and neither has any tree containing it. -/
example (tag : Byte) (p : List Byte) (h : 2 ^ 64 ≤ p.length) : hashFrame? tag p = none := by
  simp [hashFrame?, Nat.not_lt.mpr h]

/-! Rejected claims. -/

def hardBit : Bool :=
  let rec work : Nat → Bool
    | 0 => true
    | n + 1 => work n && work n
  work 1000

/-- A digest that is not a numeral: the kernel accepts the theorem, the check does not. -/
def symbolic : Nat := 
  if hardBit then 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2
  else 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2

theorem factorSymbolic : FactorClaim symbolic := by
  have : symbolic =
      0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 := by unfold symbolic; split <;> rfl
  rw [this]; exact factor

/-- error: the digest in `ConcreteTest.factorSymbolic` is not a numeral:
  symbolic -/
#guard_msgs in
#check_claim factorSymbolic : FactorClaim

/-- A claim about a different property. -/
def SelfClaim (D : Nat) : Prop := ∃ t, t = num 1000003 ∧ ConcreteTree t D

theorem self : SelfClaim
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 := ⟨witness% num 1000003, rfl, by concrete_tree⟩

/-- error: `ConcreteTest.self` does not prove the expected claim:
  SelfClaim 48849754484521227280643940396817176801944237178889311435921431833814081023426 -/
#guard_msgs in
#check_claim self : FactorClaim

end ConcreteTest
