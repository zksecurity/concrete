import Concrete.Sha3Spec.Lanes

/-! # θ on the packed state -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

/-- Column parities: five bits per slot. -/
def parS (s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.xor (Nat.shiftRight s 5) (Nat.xor (Nat.shiftRight s 10)
    (Nat.xor (Nat.shiftRight s 15) (Nat.shiftRight s 20))))) (blk 25 5 64)

/-- `D[x] = C[x - 1] ^ rot(C[x + 1], 1)`, in the first five lanes. -/
def dS (c : Nat) : Nat :=
  Nat.xor
    (Nat.lor (Nat.land (Nat.shiftLeft c 1) (blk 25 5 64)) (Nat.land (Nat.shiftRight c 4) (blk 25 1 64)))
    (Sha3.fold (Nat.shiftLeft (Nat.lor (Nat.land (Nat.shiftRight c 1) (blk 25 5 64))
      (Nat.land (Nat.shiftLeft c 4) (blk 25 1 64 <<< 4))) 25))

def thetaS (s : Nat) : Nat := Nat.xor s (Nat.mul (dS (parS s)) 0x108421)

theorem parS_testBit (s z x : Nat) (hz : z < 64) (hx : x < 5) :
    (parS s).testBit (25 * z + x) = (s.testBit (25 * z + x) ^^ (s.testBit (25 * z + x + 5) ^^
      (s.testBit (25 * z + x + 10) ^^ (s.testBit (25 * z + x + 15) ^^
        s.testBit (25 * z + x + 20))))) := by
  simp only [parS, testBit_land, testBit_nxor, testBit_shr, testBit_blk (show 5 ≤ 25 by decide)]
  rw [decide_eq_true (by omega), Bool.and_true]

theorem parS_testBit0 (s z : Nat) (hz : z < 64) :
    (parS s).testBit (25 * z) = (s.testBit (25 * z) ^^ (s.testBit (25 * z + 5) ^^
      (s.testBit (25 * z + 10) ^^ (s.testBit (25 * z + 15) ^^ s.testBit (25 * z + 20))))) := by
  simpa using parS_testBit s z 0 hz (by decide)

theorem parS_testBit_hi (s j : Nat) (h : 5 ≤ j % 25 ∨ 1600 ≤ j) : (parS s).testBit j = false := by
  simp only [parS, testBit_land, testBit_blk (show 5 ≤ 25 by decide)]
  rw [decide_eq_false (by omega), Bool.and_false]

theorem dS_testBit (c z x : Nat) (hc : ∀ j, 5 ≤ j % 25 → c.testBit j = false)
    (hz : z < 64) (hx : x < 5) :
    (dS c).testBit (25 * z + x) =
      (c.testBit (25 * z + (x + 4) % 5) ^^ c.testBit (25 * ((z + 63) % 64) + (x + 1) % 5)) := by
  simp only [dS, testBit_nxor, testBit_lor, testBit_land, testBit_shl, testBit_shr, fold_testBit,
    testBit_blk (show 5 ≤ 25 by decide), testBit_blk (show 1 ≤ 25 by decide),
    testBit_blk_shl (show 1 ≤ 25 by decide)]
  interval_cases x <;> bits_simp <;> split_decides <;> (try simp (disch := omega) only [hc]) <;>
    bits_simp <;> unify_bits

theorem parS_hi (s : Nat) : ∀ j, 5 ≤ j % 25 → (parS s).testBit j = false :=
  fun j h => parS_testBit_hi s j (Or.inl h)

theorem dS_testBit0 (c z : Nat) (hc : ∀ j, 5 ≤ j % 25 → c.testBit j = false) (hz : z < 64) :
    (dS c).testBit (25 * z) =
      (c.testBit (25 * z + 4) ^^ c.testBit (25 * ((z + 63) % 64) + 1)) := by
  simpa using dS_testBit c z 0 hc hz (by decide)

theorem dS_testBit_hi (c j : Nat) (h : 5 ≤ j % 25 ∨ 1600 ≤ j) : (dS c).testBit j = false := by
  simp only [dS, testBit_nxor, testBit_lor, testBit_land, testBit_shl, testBit_shr, fold_testBit,
    testBit_blk (show 5 ≤ 25 by decide), testBit_blk (show 1 ≤ 25 by decide),
    testBit_blk_shl (show 1 ≤ 25 by decide)]
  bits_simp <;> split_decides

theorem dS_disj (c d e : Nat)
    (hres : ∀ j, d ≤ j → e ≤ j → (j - d) % 25 < 5 → 5 ≤ (j - e) % 25) :
    ∀ j, d ≤ j → e ≤ j → (dS c).testBit (j - d) = true → (dS c).testBit (j - e) = false := by
  intro j hd he h
  apply dS_testBit_hi
  left
  apply hres j hd he
  by_contra hc
  rw [dS_testBit_hi c _ (Or.inl (by omega))] at h
  contradiction

theorem k_theta : (0x108421 : Nat) = psum [0, 5, 10, 15, 20] := by decide +kernel

theorem thetaS_testBit (s i : Nat) :
    (thetaS s).testBit i = (s.testBit i ^^ [0, 5, 10, 15, 20].any fun d =>
      decide (d ≤ i) && (dS (parS s)).testBit (i - d)) := by
  rw [thetaS, testBit_nxor, Nat.mul_eq, k_theta, testBit_mul_psum]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  and_intros <;> exact dS_disj _ _ _ (by omega)

theorem guard_dS (c d i : Nat) (h : d ≤ i → 5 ≤ (i - d) % 25 ∨ 1600 ≤ i - d) :
    (decide (d ≤ i) && (dS c).testBit (i - d)) = false := by
  by_cases hd : d ≤ i
  · rw [dS_testBit_hi _ _ (h hd), Bool.and_false]
  · simp [hd]

theorem unpack_theta (s : Nat) : unpack (thetaS s) = θ (unpack s) := by
  apply Vector.ext; intro x hx; apply Vector.ext; intro y hy
  apply BitVec.eq_of_getLsbD_eq; intro z hz
  change z < 64 at hz
  rw [getLsbD_unpack _ _ _ _ hx hy]
  rw [theta_get _ _ _ hx hy]
  simp only [colp, BitVec.getLsbD_xor, getLsbD_rotateLeft64]
  repeat rw [getLsbD_unpack]
  simp only [thetaS_testBit, List.any_cons, List.any_nil, Bool.or_false]
  interval_cases x <;> interval_cases y <;>
    (try simp (disch := omega) only [guard_dS, Bool.false_or, Bool.or_false]) <;>
    bits_simp <;>
    (try simp (disch := omega) only [dS_testBit _ _ _ (parS_hi s), dS_testBit0 _ _ (parS_hi s), parS_testBit, parS_testBit0]) <;> bits_simp <;>
    split_decides <;> unify_bits

end Concrete.Sha3Spec
