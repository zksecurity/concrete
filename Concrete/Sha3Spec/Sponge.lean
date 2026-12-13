import Concrete.Sha3Spec.Permute
import Concrete.Sha3Spec.Block
import Concrete.Bytes
import Wychelean.Hashes.SHA3.Properties

/-!
# Absorbing, padding and squeezing

`Concrete.Sha3.absorb` absorbs the padded message block by block as FIPS 202's sponge does,
`Concrete.Sha3.pad` is pad10*1 after the SHA3 suffix, and the digest is the first 256 bits.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak Wychelean.Hashes.SHA3 Wychelean.Hashes.SHA3.Internal

/-! ## Absorbing -/

theorem toVec_xor_packBlock (s blk : Nat) (hblk : blk < 2 ^ 1088) (B : BitVec 1088)
    (hB : ∀ k < 1088, B.getLsbD k = blk.testBit k) :
    toVec (Nat.xor s (Sha3.packBlock blk)) = toVec s ^^^ B.setWidth (b .w1600) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 1600 at hi
  rw [BitVec.getLsbD_xor, getLsbD_toVec, getLsbD_toVec, BitVec.getLsbD_setWidth, testBit_nxor,
    packBlock_testBit blk hblk i hi, decide_eq_true (show i < b .w1600 from hi),
    decide_eq_true hi, Bool.true_and, Bool.true_and, Bool.true_and]
  by_cases h : i < 1088
  · rw [decide_eq_true h, hB i h, Bool.true_and]
  · rw [decide_eq_false h, BitVec.getLsbD_of_ge B i (by omega), Bool.false_and]

theorem toVec_absorbBlock (s blk : Nat) (hblk : blk < 2 ^ 1088) (B : BitVec 1088)
    (hB : ∀ k < 1088, B.getLsbD k = blk.testBit k) :
    toVec (Sha3.absorbBlock s blk) = keccak_f .w1600 (toVec s ^^^ B.setWidth (b .w1600)) := by
  rw [Sha3.absorbBlock, ← keccak_f_toVec, toVec_xor_packBlock s blk hblk B hB]

set_option exponentiation.threshold 1600 in
theorem absorb_toVec (p nb : Nat) {m : Nat} (P : BitVec m)
    (hP : ∀ i < 1088 * nb, P.getLsbD i = p.testBit i) :
    ∀ k ≤ nb, ∀ s, toVec (Sha3.absorb p nb k s) =
      Fin.foldl k (fun S (j : Fin k) => keccak_f .w1600
        (S ^^^ (P.extractLsb' ((nb - k + j.val) * 1088) 1088).setWidth (b .w1600))) (toVec s) := by
  intro k
  induction k with
  | zero => intro _ s; simp only [Sha3.absorb.eq_def, Fin.foldl_zero]
  | succ k ih =>
    intro hk s
    rw [Sha3.absorb.eq_def]
    dsimp only
    rw [m61, ih (by omega), Fin.foldl_succ]
    have hblk : Nat.land (Nat.shiftRight p (Nat.mul 1088 (Nat.sub nb (k + 1)))) (2 ^ 1088 - 1) <
        2 ^ 1088 := by
      change _ &&& 2 ^ 1088 - 1 < _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    have hf : (fun S (j : Fin k) => keccak_f .w1600
        (S ^^^ (P.extractLsb' ((nb - k + j.val) * 1088) 1088).setWidth (b .w1600))) =
        (fun S (j : Fin k) => keccak_f .w1600
          (S ^^^ (P.extractLsb' ((nb - (k + 1) + j.succ.val) * 1088) 1088).setWidth (b .w1600))) := by
      funext S j
      rw [Fin.val_succ, show nb - (k + 1) + (j.val + 1) = nb - k + j.val by omega]
    rw [hf, toVec_absorbBlock _ _ hblk]
    intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, hP _ (by
      simp only [Fin.val_zero]
      have : nb - (k + 1) < nb := by omega
      nlinarith)]
    simp only [testBit_land, testBit_shr, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
      Bool.and_true, Fin.val_zero, Nat.add_zero, Nat.mul_eq, Nat.sub_eq]
    congr 1
    ring

/-! ## Bytes and bits -/

theorem testBit_leValue (bs : List Byte) (i : Nat) :
    (leValue bs).testBit i = if h : i / 8 < bs.length then bs[i / 8].getLsbD (i % 8) else false := by
  induction bs generalizing i with
  | nil => simp [leValue]
  | cons x bs ih =>
    have hv : leValue (x :: bs) = 2 ^ 8 * leValue bs + x.toNat := by
      change x.toNat + 256 * leValue bs = _
      omega
    rw [hv, Nat.testBit_two_pow_mul_add _ x.isLt]
    by_cases hi : i < 8
    · have h0 : i / 8 = 0 := by omega
      simp [hi, h0, Nat.mod_eq_of_lt hi, BitVec.testBit_toNat]
    · have h1 : i / 8 = (i - 8) / 8 + 1 := by omega
      have h2 : i % 8 = (i - 8) % 8 := by omega
      simp only [hi, ite_false, ih, h1, h2, List.length_cons, Nat.add_lt_add_iff_right,
        List.getElem_cons_succ]

theorem leValue_lt (bs : List Byte) : leValue bs < 2 ^ (8 * bs.length) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_leValue, dite_eq_right (by omega)]

theorem leValue_toBytesLE {n : Nat} (v : BitVec (8 * n)) :
    leValue ((BitVec.toBytesLE v).toList.map UInt8.toBitVec) = v.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_leValue, BitVec.testBit_toNat]
  split
  · next h =>
    simp only [List.length_map, Vector.length_toList] at h
    simp only [List.getElem_map, Vector.getElem_toList]
    rw [BitVec.getLsbD_toBytesLE _ _ h _ (Nat.mod_lt _ (by decide))]
    congr 1
    omega
  · next h =>
    simp only [List.length_map, Vector.length_toList] at h
    exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

/-! ## Padding -/

theorem testBit_six (k : Nat) : (6 : Nat).testBit k = (decide (k = 1) || decide (k = 2)) := by
  by_cases hk : k < 3
  · interval_cases k <;> rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 6 < 2 ^ 3 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [show ¬ k = 1 by omega, show ¬ k = 2 by omega, decide_false, Bool.or_false]

theorem testBit_x80 (k : Nat) : (0x80 : Nat).testBit k = decide (k = 7) := by
  rw [show (0x80 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]
  simp only [decide_eq_decide]
  omega

theorem padLen_eq (n : Nat) : 2 + 8 * n + padLen 1088 (2 + 8 * n) = 1088 * (n / 136 + 1) := by
  simp only [padLen, padLen.j]
  omega

/-- The message as the specification reads it. -/
def msgOf (bs : List Byte) : ByteVec bs.length := ⟨(bs.map UInt8.ofBitVec).toArray, by simp⟩

theorem getLsbD_msg (bs : List Byte) (i : Nat) (hi : i < 8 * bs.length) :
    (BitVec.ofBytesLE (msgOf bs)).getLsbD i = (leValue bs).testBit i := by
  rw [BitVec.getLsbD_ofBytesLE _ _ hi, testBit_leValue, dite_eq_left (by omega)]
  simp [msgOf]

theorem getLsbD_hashSuffix (t : Nat) : hashSuffix.getLsbD t = decide (t = 1) := by
  by_cases ht : t < 2
  · interval_cases t <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

theorem getLsbD_one1 (t : Nat) : (1 : BitVec 1).getLsbD t = decide (t = 0) := by
  by_cases ht : t < 1
  · interval_cases t; rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

theorem getLsbD_zero' (n t : Nat) : (0 : BitVec n).getLsbD t = false := by
  simp

/-- The padded message, `pad10*1` after the suffix `01`, agrees with `Concrete.Sha3.pad`. -/
theorem pad_bits (bs : List Byte) (i : Nat) (hi : i < 1088 * (bs.length / 136 + 1)) :
    («pad10*1» 1088 (2 + 8 * bs.length) ++ (hashSuffix ++ BitVec.ofBytesLE (msgOf bs))).getLsbD i =
      (Sha3.pad bs.length (leValue bs) (bs.length / 136 + 1)).testBit i := by
  have hw := padLen_eq bs.length
  have hm : ∀ j, 8 * bs.length ≤ j → (leValue bs).testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (leValue_lt bs)
      (Nat.pow_le_pow_right (by decide) hj))
  have hN : 8 * bs.length + 4 ≤ 1088 * (bs.length / 136 + 1) := by omega
  simp only [padLen] at hw
  simp only [Sha3.pad, testBit_lor, testBit_shl, Nat.mul_eq, Nat.sub_eq, testBit_six, testBit_x80,
    BitVec.getLsbD_append, «pad10*1», getLsbD_hashSuffix, getLsbD_one1, getLsbD_zero']
  generalize 1088 * (bs.length / 136 + 1) = N at hi hw hN ⊢
  simp only [padLen.j] at hw ⊢
  split_ifs <;> (try rw [getLsbD_msg bs i (by omega)]) <;>
    (try simp (disch := omega) only [hm, Bool.false_or, Bool.or_false]) <;>
    split_decides <;> first | (exfalso; omega) | unify_bits

end Concrete.Sha3Spec
