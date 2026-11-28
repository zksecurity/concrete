import Concrete.Sha3Spec.Theta
import Concrete.Sha3Spec.RhoPiLanes3

/-!
# Keccak-f[1600] on the packed state

One packed round is `Rnd` on the unpacked state, and the 24 written-out rounds of
`Concrete.Sha3.permute` are `keccak_f`.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

theorem round_eq (s rc : Nat) : Sha3.round s rc = chiS (rhoPiS (thetaS s)) rc := by
  rw [Sha3.round, Sha3.theta, rhoPi_eq, m21, m22, m24]
  rfl

theorem unpack_round (s rc : Nat) (idx : Int)
    (hrc : ∀ i, rc.testBit i =
      (decide (i % 25 = 0 ∧ i < 1600) && (ι.RC .w1600 idx).getLsbD (i / 25))) :
    unpack (Sha3.round s rc) = Rnd (unpack s) idx := by
  rw [round_eq, ← chi_eq, unpack_chi _ _ idx hrc, unpack_rhoPi, unpack_theta]
  rfl

/-! ## Round constants -/

theorem testBit_spr (n v i : Nat) :
    (spr n v).testBit i = (decide (i % 25 = 0 ∧ i < 25 * n) && v.testBit (i / 25)) := by
  induction n generalizing v i with
  | zero => simp [spr]
  | succ n ih =>
    rw [spr, Nat.testBit_or, Nat.testBit_shiftLeft, ih,
      show v % 2 = v % 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_ge i 25 with hi | hi
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp
      · simp [show ¬ i < 1 by omega, show ¬ 25 ≤ i by omega, show ¬ i % 25 = 0 by omega]
    · have hd : i / 25 = (i - 25) / 25 + 1 := by omega
      rw [hd, Nat.testBit_succ]
      simp only [show ¬ i < 1 by omega, decide_false, Bool.false_and, Bool.false_or, ge_iff_le,
        hi, decide_true, Bool.true_and]
      congr 1
      simp only [decide_eq_decide]
      omega

theorem rc_val (k : Fin 24) : ι.RC .w1600 (k.val : Int) = roundConstants1600[k] := by
  rw [← roundConstants1600_eq]
  simp

theorem hrc_of (k : Fin 24) (v : Nat) (hv : roundConstants1600[k] = BitVec.ofNat 64 v) (i : Nat) :
    (spr 64 v).testBit i =
      (decide (i % 25 = 0 ∧ i < 1600) && (ι.RC .w1600 (k.val : Int)).getLsbD (i / 25)) := by
  rw [testBit_spr, rc_val, hv]
  change _ = (_ && (BitVec.ofNat 64 v).getLsbD (i / 25))
  rw [BitVec.getLsbD_ofNat]
  by_cases h : i % 25 = 0 ∧ i < 1600
  · rw [decide_eq_true (by omega : i / 25 < 64)]
    simp [h]
  · simp [h]

theorem spr_one : (1 : Nat) = spr 64 1 := by decide +kernel

theorem unpack_round0 (s : Nat) : unpack (Sha3.round s 1) = Rnd (unpack s) 0 := by
  rw [spr_one]
  exact unpack_round s _ ((0 : Nat) : Int) (hrc_of 0 _ (by decide))

theorem unpack_round1 (s : Nat) : unpack (Sha3.round s (spr 64 0x8082)) = Rnd (unpack s) 1 := by
  exact unpack_round s _ ((1 : Nat) : Int) (hrc_of 1 _ (by decide))

theorem unpack_round2 (s : Nat) : unpack (Sha3.round s (spr 64 0x800000000000808a)) = Rnd (unpack s) 2 := by
  exact unpack_round s _ ((2 : Nat) : Int) (hrc_of 2 _ (by decide))

theorem unpack_round3 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000080008000)) = Rnd (unpack s) 3 := by
  exact unpack_round s _ ((3 : Nat) : Int) (hrc_of 3 _ (by decide))

theorem unpack_round4 (s : Nat) : unpack (Sha3.round s (spr 64 0x808b)) = Rnd (unpack s) 4 := by
  exact unpack_round s _ ((4 : Nat) : Int) (hrc_of 4 _ (by decide))

theorem unpack_round5 (s : Nat) : unpack (Sha3.round s (spr 64 0x80000001)) = Rnd (unpack s) 5 := by
  exact unpack_round s _ ((5 : Nat) : Int) (hrc_of 5 _ (by decide))

theorem unpack_round6 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000080008081)) = Rnd (unpack s) 6 := by
  exact unpack_round s _ ((6 : Nat) : Int) (hrc_of 6 _ (by decide))

theorem unpack_round7 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000000008009)) = Rnd (unpack s) 7 := by
  exact unpack_round s _ ((7 : Nat) : Int) (hrc_of 7 _ (by decide))

theorem unpack_round8 (s : Nat) : unpack (Sha3.round s (spr 64 0x8a)) = Rnd (unpack s) 8 := by
  exact unpack_round s _ ((8 : Nat) : Int) (hrc_of 8 _ (by decide))

theorem unpack_round9 (s : Nat) : unpack (Sha3.round s (spr 64 0x88)) = Rnd (unpack s) 9 := by
  exact unpack_round s _ ((9 : Nat) : Int) (hrc_of 9 _ (by decide))

theorem unpack_round10 (s : Nat) : unpack (Sha3.round s (spr 64 0x80008009)) = Rnd (unpack s) 10 := by
  exact unpack_round s _ ((10 : Nat) : Int) (hrc_of 10 _ (by decide))

theorem unpack_round11 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000a)) = Rnd (unpack s) 11 := by
  exact unpack_round s _ ((11 : Nat) : Int) (hrc_of 11 _ (by decide))

theorem unpack_round12 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000808b)) = Rnd (unpack s) 12 := by
  exact unpack_round s _ ((12 : Nat) : Int) (hrc_of 12 _ (by decide))

theorem unpack_round13 (s : Nat) : unpack (Sha3.round s (spr 64 0x800000000000008b)) = Rnd (unpack s) 13 := by
  exact unpack_round s _ ((13 : Nat) : Int) (hrc_of 13 _ (by decide))

theorem unpack_round14 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000000008089)) = Rnd (unpack s) 14 := by
  exact unpack_round s _ ((14 : Nat) : Int) (hrc_of 14 _ (by decide))

theorem unpack_round15 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000000008003)) = Rnd (unpack s) 15 := by
  exact unpack_round s _ ((15 : Nat) : Int) (hrc_of 15 _ (by decide))

theorem unpack_round16 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000000008002)) = Rnd (unpack s) 16 := by
  exact unpack_round s _ ((16 : Nat) : Int) (hrc_of 16 _ (by decide))

theorem unpack_round17 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000000000080)) = Rnd (unpack s) 17 := by
  exact unpack_round s _ ((17 : Nat) : Int) (hrc_of 17 _ (by decide))

theorem unpack_round18 (s : Nat) : unpack (Sha3.round s (spr 64 0x800a)) = Rnd (unpack s) 18 := by
  exact unpack_round s _ ((18 : Nat) : Int) (hrc_of 18 _ (by decide))

theorem unpack_round19 (s : Nat) : unpack (Sha3.round s (spr 64 0x800000008000000a)) = Rnd (unpack s) 19 := by
  exact unpack_round s _ ((19 : Nat) : Int) (hrc_of 19 _ (by decide))

theorem unpack_round20 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000080008081)) = Rnd (unpack s) 20 := by
  exact unpack_round s _ ((20 : Nat) : Int) (hrc_of 20 _ (by decide))

theorem unpack_round21 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000000008080)) = Rnd (unpack s) 21 := by
  exact unpack_round s _ ((21 : Nat) : Int) (hrc_of 21 _ (by decide))

theorem unpack_round22 (s : Nat) : unpack (Sha3.round s (spr 64 0x80000001)) = Rnd (unpack s) 22 := by
  exact unpack_round s _ ((22 : Nat) : Int) (hrc_of 22 _ (by decide))

theorem unpack_round23 (s : Nat) : unpack (Sha3.round s (spr 64 0x8000000080008008)) = Rnd (unpack s) 23 := by
  exact unpack_round s _ ((23 : Nat) : Int) (hrc_of 23 _ (by decide))

theorem roundIndex_eq (j : Nat) : roundIndex .w1600 24 j = (j : Int) := by
  simp [roundIndex]

theorem fin_foldl_range {α : Type} (g : α → Nat → α) (n : Nat) (x : α) :
    Fin.foldl n (fun a (j : Fin n) => g a j.val) x = (List.range n).foldl g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, List.range_succ, List.foldl_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.foldl_cons, List.foldl_nil]
    rw [ih]

theorem range24 : List.range 24 =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by
  rfl

theorem unpack_permute (s : Nat) :
    unpack (Sha3.permute s) =
      Fin.foldl 24 (fun A (j : Fin 24) => Rnd A (roundIndex .w1600 24 j)) (unpack s) := by
  rw [fin_foldl_range (fun A j => Rnd A (roundIndex .w1600 24 j)), range24, Sha3.permute,
    m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36, m37, m38, m39, m40,
    m41, m42, m43, m44, m46, m48]
  simp only [List.foldl_cons, List.foldl_nil, roundIndex_eq, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one]
  rw [unpack_round23, unpack_round22, unpack_round21, unpack_round20, unpack_round19,
    unpack_round18, unpack_round17, unpack_round16, unpack_round15, unpack_round14,
    unpack_round13, unpack_round12, unpack_round11, unpack_round10, unpack_round9, unpack_round8,
    unpack_round7, unpack_round6, unpack_round5, unpack_round4, unpack_round3, unpack_round2,
    unpack_round1, unpack_round0]

/-- The packed state as the specification's bit vector. -/
def toVec (s : Nat) : BitVec (b .w1600) := stateToVec (unpack s)

theorem keccak_f_toVec (s : Nat) : keccak_f .w1600 (toVec s) = toVec (Sha3.permute s) := by
  rw [keccak_f_eq, toVec, toVec, keccak_p, vecToState_stateToVec, unpack_permute]
  rfl

theorem getLsbD_toVec (s i : Nat) :
    (toVec s).getLsbD i = (decide (i < 1600) && s.testBit (25 * (i % 64) + i / 64)) := by
  by_cases hi : i < 1600
  · have hw : w Width.w1600 = 64 := rfl
    simp only [toVec, stateToVec, BitVec.getLsbD_ofBitsLE _ _ hi, Vector.getElem_ofFn]
    rw [getLsbD_unpack _ _ _ _ (by rw [hw]; omega) (by rw [hw]; omega)]
    simp only [hi, decide_true, Bool.true_and, hw]
    rw [decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
    congr 1
    omega
  · simp only [hi, decide_false, Bool.false_and]
    exact BitVec.getLsbD_of_ge _ _ (by change 1600 ≤ i; omega)

end Concrete.Sha3Spec
