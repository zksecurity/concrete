import Wychelean.Hashes.SHA3.Basic
import Concrete.Tree
import Concrete.Sha3Spec.Sponge

/-!
# SHA3-256 against FIPS 202

`sha3`, which the kernel evaluates, equals SHA3-256 as specified in wychelean.
-/

namespace Concrete

/-- The output bytes of SHA3-256 as specified (FIPS 202, wychelean). -/
def sha3SpecBytes (bs : List Byte) : List Byte :=
  let msg : Wychelean.ByteVec bs.length := ⟨(bs.map UInt8.ofBitVec).toArray, by simp⟩
  (Wychelean.Hashes.SHA3.sha3_256 msg).toList.map UInt8.toBitVec

/-- SHA3-256 of a byte string as specified, its output bytes read highest first. -/
def sha3Spec (bs : List Byte) : Nat := beValue (sha3SpecBytes bs)

open Wychelean.Permutations.Keccak Wychelean.Hashes.SHA3 Wychelean.Hashes.SHA3.Internal in
/-- The packed sponge's output, lowest byte first, is the specified output. -/
theorem sponge_eq_spec (bs : List Byte) :
    Sha3.hash bs.length (leValue bs) % 2 ^ 256 = leValue (sha3SpecBytes bs) := by
  have hspec : leValue (sha3SpecBytes bs) =
      (sha3_256_bits (BitVec.ofBytesLE (Sha3Spec.msgOf bs))).toNat :=
    Sha3Spec.leValue_toBytesLE _
  have key : Internal.absorb (keccak_f .w1600) 1088
      (hashSuffix ++ BitVec.ofBytesLE (Sha3Spec.msgOf bs)) =
      Sha3Spec.toVec (Sha3.absorb (Sha3.pad bs.length (leValue bs) (bs.length / 136 + 1))
        (bs.length / 136 + 1) (bs.length / 136 + 1) 0) := by
    rw [Sha3Spec.absorb_toVec _ _ _ (Sha3Spec.pad_bits bs) _ (Nat.le_refl _)]
    have h0 : Sha3Spec.toVec 0 = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [Sha3Spec.getLsbD_toVec]
      simp
    rw [h0]
    unfold Internal.absorb
    rw [show (2 + 8 * bs.length + padLen 1088 (2 + 8 * bs.length)) / 1088 = bs.length / 136 + 1 by
      rw [Sha3Spec.padLen_eq]; omega]
    simp only [Nat.sub_self, Nat.zero_add]
    rfl
  rw [hspec]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, Nat.testBit_mod_two_pow]
  change _ = (squeeze (keccak_f .w1600) 1088
    (Internal.absorb (keccak_f .w1600) 1088 (hashSuffix ++ BitVec.ofBytesLE (Sha3Spec.msgOf bs)))
    256 (by decide)).getLsbD i
  rw [squeeze.eq_1, dite_eq_left (by decide), BitVec.getLsbD_extractLsb', key, Sha3Spec.getLsbD_toVec,
    Nat.zero_add]
  change (decide (i < 256) && (Sha3.digest (Sha3.absorb (Sha3.pad bs.length (leValue bs)
    (bs.length / 136 + 1)) (bs.length / 136 + 1) (bs.length / 136 + 1) 0)).testBit i) = _
  rw [Sha3Spec.digest_testBit]
  by_cases h : i < 256
  · simp [h, show i < 1600 by omega]
  · simp [h]

/-- The packed, kernel-evaluated SHA3-256 is FIPS 202's SHA3-256. -/
theorem sha3_eq_spec (bs : List Byte) : sha3 bs = sha3Spec bs := by
  have hl : (sha3SpecBytes bs).length = 32 := by simp [sha3SpecBytes]
  rw [sha3, ofSponge, sha3Spec, ← leBytes_mod, show (256 : Nat) ^ 32 = 2 ^ 256 by decide,
    sponge_eq_spec, ← hl, leBytes_leValue]

end Concrete
