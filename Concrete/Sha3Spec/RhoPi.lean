import Concrete.Sha3Spec.Chi

/-! # ρ and π on the packed state: the five multiplications -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

def rhoPiS (s : Nat) : Nat :=
  Sha3.fold ((Nat.lor (Nat.lor (Nat.lor (Nat.lor
    (Nat.land (Nat.mul (Nat.land s (blk 5 1 320)) (psum [0, 72, 444, 911, 1033])) ((blk 25 1 64 <<< 0) ||| (blk 25 1 64 <<< 82) ||| (blk 25 1 64 <<< 464) ||| (blk 25 1 64 <<< 916) ||| (blk 25 1 64 <<< 1048)))
    (Nat.land (Nat.mul (Nat.land s (blk 5 1 320 <<< 1)) (psum [34, 53, 256, 1095, 1117])) ((blk 25 1 64 <<< 35) ||| (blk 25 1 64 <<< 74) ||| (blk 25 1 64 <<< 267) ||| (blk 25 1 64 <<< 1101) ||| (blk 25 1 64 <<< 1133))))
    (Nat.land (Nat.mul (Nat.land s (blk 5 1 320 <<< 2)) (psum [154, 376, 1065, 1512, 1568])) ((blk 25 1 64 <<< 161) ||| (blk 25 1 64 <<< 393) ||| (blk 25 1 64 <<< 1077) ||| (blk 25 1 64 <<< 1534) ||| (blk 25 1 64 <<< 1570))))
    (Nat.land (Nat.mul (Nat.land s (blk 5 1 320 <<< 3)) (psum [510, 624, 702, 1388, 1396])) ((blk 25 1 64 <<< 528) ||| (blk 25 1 64 <<< 637) ||| (blk 25 1 64 <<< 705) ||| (blk 25 1 64 <<< 1396) ||| (blk 25 1 64 <<< 1419))))
    (Nat.land (Nat.mul (Nat.land s (blk 5 1 320 <<< 4)) (psum [194, 330, 497, 686, 983])) ((blk 25 1 64 <<< 213) ||| (blk 25 1 64 <<< 354) ||| (blk 25 1 64 <<< 506) ||| (blk 25 1 64 <<< 690) ||| (blk 25 1 64 <<< 997)))))

theorem rhoPi_eq (s rc : Nat) : Sha3.rhoPi s rc = chiS (rhoPiS s) rc := by
  rw [Sha3.rhoPi, chi_eq, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m2, m19, m20]
  rfl

/-- One group of five lanes, moved by one multiplication. -/
theorem grp_testBit (s M r : Nat) (hM : ∀ j, M.testBit j = true → j % 5 = r) (ds : List Nat)
    (hds : ds.Pairwise fun d e => d % 5 ≠ e % 5) (i : Nat) :
    (Nat.mul (Nat.land s M) (psum ds)).testBit i =
      ds.any fun d => decide (d ≤ i) && (s.testBit (i - d) && M.testBit (i - d)) := by
  rw [Nat.mul_eq, testBit_mul_psum]
  · simp only [testBit_land]
  · refine hds.imp fun {d e} hde j hd he h => ?_
    rw [testBit_land, Bool.and_eq_true] at h
    have h1 := hM _ h.2
    rw [testBit_land]
    cases hm : M.testBit (j - e)
    · simp
    · have h2 := hM _ hm
      omega

theorem blk_shl_res (r : Nat) (hr : r < 5) :
    ∀ j, (blk 5 1 320 <<< r).testBit j = true → j % 5 = r := by
  intro j h
  rw [testBit_blk_shl (by decide)] at h
  simp only [decide_eq_true_eq] at h
  omega

theorem blk_res : ∀ j, (blk 5 1 320).testBit j = true → j % 5 = 0 := by
  intro j h
  rw [testBit_blk (by decide)] at h
  simp only [decide_eq_true_eq] at h
  omega


theorem off00 : ρ.Offsets[0][0] = 0 := by rw [rhoOffsets_eq_table2]; rfl
theorem off01 : ρ.Offsets[0][1] = 36 := by rw [rhoOffsets_eq_table2]; rfl
theorem off02 : ρ.Offsets[0][2] = 3 := by rw [rhoOffsets_eq_table2]; rfl
theorem off03 : ρ.Offsets[0][3] = 105 := by rw [rhoOffsets_eq_table2]; rfl
theorem off04 : ρ.Offsets[0][4] = 210 := by rw [rhoOffsets_eq_table2]; rfl
theorem off10 : ρ.Offsets[1][0] = 1 := by rw [rhoOffsets_eq_table2]; rfl
theorem off11 : ρ.Offsets[1][1] = 300 := by rw [rhoOffsets_eq_table2]; rfl
theorem off12 : ρ.Offsets[1][2] = 10 := by rw [rhoOffsets_eq_table2]; rfl
theorem off13 : ρ.Offsets[1][3] = 45 := by rw [rhoOffsets_eq_table2]; rfl
theorem off14 : ρ.Offsets[1][4] = 66 := by rw [rhoOffsets_eq_table2]; rfl
theorem off20 : ρ.Offsets[2][0] = 190 := by rw [rhoOffsets_eq_table2]; rfl
theorem off21 : ρ.Offsets[2][1] = 6 := by rw [rhoOffsets_eq_table2]; rfl
theorem off22 : ρ.Offsets[2][2] = 171 := by rw [rhoOffsets_eq_table2]; rfl
theorem off23 : ρ.Offsets[2][3] = 15 := by rw [rhoOffsets_eq_table2]; rfl
theorem off24 : ρ.Offsets[2][4] = 253 := by rw [rhoOffsets_eq_table2]; rfl
theorem off30 : ρ.Offsets[3][0] = 28 := by rw [rhoOffsets_eq_table2]; rfl
theorem off31 : ρ.Offsets[3][1] = 55 := by rw [rhoOffsets_eq_table2]; rfl
theorem off32 : ρ.Offsets[3][2] = 153 := by rw [rhoOffsets_eq_table2]; rfl
theorem off33 : ρ.Offsets[3][3] = 21 := by rw [rhoOffsets_eq_table2]; rfl
theorem off34 : ρ.Offsets[3][4] = 120 := by rw [rhoOffsets_eq_table2]; rfl
theorem off40 : ρ.Offsets[4][0] = 91 := by rw [rhoOffsets_eq_table2]; rfl
theorem off41 : ρ.Offsets[4][1] = 276 := by rw [rhoOffsets_eq_table2]; rfl
theorem off42 : ρ.Offsets[4][2] = 231 := by rw [rhoOffsets_eq_table2]; rfl
theorem off43 : ρ.Offsets[4][3] = 136 := by rw [rhoOffsets_eq_table2]; rfl
theorem off44 : ρ.Offsets[4][4] = 78 := by rw [rhoOffsets_eq_table2]; rfl

/-- One output lane of ρ∘π: expand the five groups, drop those whose masks miss the lane,
and match the surviving copies with the rotated source lane. -/
macro "rhopi_lane " s:term : tactic => `(tactic| (
  have grp0 := grp_testBit $s _ 0 blk_res [0, 72, 444, 911, 1033] (by decide)
  have grp1 := grp_testBit $s _ 1 (blk_shl_res 1 (by decide)) [34, 53, 256, 1095, 1117] (by decide)
  have grp2 := grp_testBit $s _ 2 (blk_shl_res 2 (by decide)) [154, 376, 1065, 1512, 1568] (by decide)
  have grp3 := grp_testBit $s _ 3 (blk_shl_res 3 (by decide)) [510, 624, 702, 1388, 1396] (by decide)
  have grp4 := grp_testBit $s _ 4 (blk_shl_res 4 (by decide)) [194, 330, 497, 686, 983] (by decide)
  simp only [rhoPiS, fold_testBit, testBit_lor, testBit_land, Nat.testBit_or,
    testBit_blk_shl (show 1 ≤ 25 by decide)]
  bits_simp
  simp only [grp0, grp1, grp2, grp3, grp4, List.any_cons, List.any_nil, Bool.or_false,
    testBit_blk_shl (show 1 ≤ 5 by decide), testBit_blk (show 1 ≤ 5 by decide)]
  bits_simp
  split_decides <;> unify_bits))

end Concrete.Sha3Spec
