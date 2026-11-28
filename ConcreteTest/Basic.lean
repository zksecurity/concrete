import Concrete.Check

/-! Tests: SHA3 vectors, numbers, composition and the literal check. -/

namespace ConcreteTest

open Concrete

/-! SHA3-256 known answers, digests as little-endian numbers. -/
example : sha3 [] =
    0x4a43f8804b0ad882fa493be44dff80f562d661a05647c15166d71ebff8c6ffa7 := by decide +kernel
example : sha3 (leBytes 3 6513249) =
    0x3215431145e2bf465b529d3e6e085f85bd90d36b2d175c04b225e24fa75d983a := by decide +kernel
example : sha3 (List.range 200 |>.map (BitVec.ofNat 8)) =
    0x99a86c4d34eccf419abe564e4c8d5b64fa980349c053f4778ce45ebf638f725f := by decide +kernel

/-! Numbers. -/

example : natBytes 0 = [] := by decide
example : natBytes 256 = [0, 1] := by decide

/-- `m` is a proper factor of `1000003 * 999983`. -/
def HasFactor (m : Nat) : Prop := 1 < m ∧ m < 1000003 * 999983 ∧ (1000003 * 999983) % m = 0

/-- A proper factor with digest `D`. -/
def FactorClaim : Nat → Prop := ClaimNat HasFactor

theorem factor_digest : ConcreteNat 1000003
    25882247542220463630622755675140761843051357254717402168318829457893460797409 := by decide +kernel

theorem factor : FactorClaim
    25882247542220463630622755675140761843051357254717402168318829457893460797409 :=
  ⟨1000003, by unfold HasFactor; decide, factor_digest⟩

/-- info: accepted: `ConcreteTest.factor` commits to 25882247542220463630622755675140761843051357254717402168318829457893460797409 (SHA3-256 e1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839); witness 1000003 -/
#guard_msgs in
#check_claim factor : FactorClaim

/-! Trees and composition. -/

def part : Tree := .node [.leaf [1, 2, 3], .leaf [4]]

theorem part_concrete : ConcreteTree part
    94387272480436271666190313851290898160403465318157219618185099131461729219799 := by decide +kernel

/-- `part` is concrete; trees containing it reuse its digest. -/
instance : Concrete part := ⟨_, part_concrete⟩

/-- A tree built from parts. It is an `abbrev`, so that instance search sees its shape. -/
abbrev whole : Tree := .node [part, .leaf [5], part, Tree.ofNat 1000003]

/-- From the instances: `part` is not hashed again. -/
theorem whole_composed : ConcreteTree whole
    25078955304550559618148036862198669685743945443401089908281329510438214165565 :=
  ConcreteTree.of_instance whole (by decide +kernel)

/-- From the digests of the children, stated explicitly. -/
theorem whole_explicit : ConcreteTree whole
    25078955304550559618148036862198669685743945443401089908281329510438214165565 :=
  ConcreteTree.node
    (.cons part_concrete (.cons rfl (.cons part_concrete (.cons rfl .nil))))
    (by decide +kernel)

theorem whole_direct : ConcreteTree whole
    25078955304550559618148036862198669685743945443401089908281329510438214165565 := by decide +kernel

/-! Rejected claims. -/

def hardBit : Bool :=
  let rec work : Nat → Bool
    | 0 => true
    | n + 1 => work n && work n
  work 1000

/-- A digest that is not a numeral: the kernel accepts the theorem, the check does not. -/
def symbolic : Nat :=
  if hardBit then 25882247542220463630622755675140761843051357254717402168318829457893460797409
  else 25882247542220463630622755675140761843051357254717402168318829457893460797409

theorem factorSymbolic : FactorClaim symbolic := by
  have : symbolic =
      25882247542220463630622755675140761843051357254717402168318829457893460797409 := by
    unfold symbolic; split <;> rfl
  rw [this]; exact factor

/-- error: the digest in `ConcreteTest.factorSymbolic` is not a numeral:
  symbolic -/
#guard_msgs in
#check_claim factorSymbolic : FactorClaim

/-- A claim about a different property. -/
def SelfClaim : Nat → Prop := ClaimNat (fun m => m = 1000003)

theorem self : SelfClaim
    25882247542220463630622755675140761843051357254717402168318829457893460797409 :=
  ⟨1000003, rfl, by decide +kernel⟩

/-- error: `ConcreteTest.self` does not prove the expected claim:
  SelfClaim 25882247542220463630622755675140761843051357254717402168318829457893460797409 -/
#guard_msgs in
#check_claim self : FactorClaim

/-! Hexadecimal. -/

example : toHex (sha3 []) =
    "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a" := by decide +kernel
example : ofHex? "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a" =
    some (sha3 []) := by decide +kernel
example : ofHex? "A7FF" = none := by decide
example : ofHex? (toHex 0) = some 0 := by decide

end ConcreteTest
