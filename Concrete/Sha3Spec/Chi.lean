import Concrete.Sha3Spec.Lanes

/-! # χ and ι on the packed state -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

/-! ## χ -/

def chiS (s rc : Nat) : Nat :=
  Nat.xor (Nat.xor s (Nat.land
    (Nat.xor (Nat.lor (Nat.land (Nat.shiftRight s 1) (blk 5 4 320))
      (Nat.land (Nat.shiftLeft s 4) (blk 5 1 320 <<< 4))) (2 ^ 1600 - 1))
    (Nat.lor (Nat.land (Nat.shiftRight s 2) (blk 5 3 320))
      (Nat.land (Nat.shiftLeft s 3) (blk 5 2 320 <<< 3))))) rc

theorem chi_eq (s rc : Nat) : Sha3.chi s rc = chiS s rc := by
  rw [Sha3.chi, m0, m1, m2, m4, m5]; rfl

theorem unpack_chi (s rc : Nat) (idx : Int)
    (hrc : ∀ i, rc.testBit i =
      (decide (i % 25 = 0 ∧ i < 1600) && (ι.RC .w1600 idx).getLsbD (i / 25))) :
    unpack (Sha3.chi s rc) = ι idx (χ (unpack s)) := by
  apply Vector.ext; intro x hx; apply Vector.ext; intro y hy
  apply BitVec.eq_of_getLsbD_eq; intro z hz
  change z < 64 at hz
  rw [getLsbD_unpack _ _ _ _ hx hy, chi_eq, iota_get _ _ _ _ hx hy, chi_get _ _ _ hx hy]
  simp only [getLsbD_ite, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  repeat rw [getLsbD_unpack]
  simp only [chiS, testBit_nxor, testBit_land, testBit_lor, testBit_shr, testBit_shl,
    testBit_blk_shl (show 1 ≤ 5 by decide), testBit_blk_shl (show 2 ≤ 5 by decide),
    testBit_blk (show 4 ≤ 5 by decide), testBit_blk (show 3 ≤ 5 by decide),
    Nat.testBit_two_pow_sub_one, hrc]
  interval_cases x <;> interval_cases y <;> bits_simp <;> split_decides <;> unify_bits

end Concrete.Sha3Spec
