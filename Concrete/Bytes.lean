
/-!
# Numbers as byte strings

Conversion between natural numbers and byte strings, lowest byte first (`le`) or highest byte
first (`be`).
-/

namespace Concrete

abbrev Byte := BitVec 8

/-- The `k` low bytes of `n`, lowest first. -/
def leBytes : Nat → Nat → List Byte
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 8 n :: leBytes k (n / 256)

/-- The number with the given bytes, lowest first. -/
def leValue (bs : List Byte) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0

theorem length_leBytes (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

/-- The `k` low bytes of `n` read back give `n` modulo `256 ^ k`. -/
theorem leValue_leBytes_mod (k n : Nat) : leValue (leBytes k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [leBytes, leValue, Nat.mod_one]
  | succ k ih =>
    change (BitVec.ofNat 8 n).toNat + 256 * leValue (leBytes k (n / 256)) = _
    rw [BitVec.toNat_ofNat, ih, show (2 : Nat) ^ 8 = 256 from rfl, Nat.pow_succ,
      Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

theorem leValue_leBytes {k n : Nat} (h : n < 256 ^ k) : leValue (leBytes k n) = n := by
  rw [leValue_leBytes_mod, Nat.mod_eq_of_lt h]

theorem leBytes_leValue (bs : List Byte) : leBytes bs.length (leValue bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.isLt
    change BitVec.ofNat 8 (b.toNat + 256 * leValue bs) ::
      leBytes bs.length ((b.toNat + 256 * leValue bs) / 256) = b :: bs
    have hdiv : (b.toNat + 256 * leValue bs) / 256 = leValue bs := by omega
    rw [hdiv, ih]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega

theorem leValue_lt (bs : List Byte) : leValue bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb := b.isLt
    change b.toNat + 256 * leValue bs < 256 ^ (bs.length + 1)
    rw [Nat.pow_succ]
    omega

theorem leBytes_mod (k n : Nat) : leBytes k (n % 256 ^ k) = leBytes k n := by
  have h := leBytes_leValue (leBytes k n)
  rw [length_leBytes, leValue_leBytes_mod] at h
  exact h

/-- The `k` low bytes of `n`, highest first. -/
def beBytes (k n : Nat) : List Byte := (leBytes k n).reverse

/-- The number with the given bytes, highest first. -/
def beValue (bs : List Byte) : Nat := leValue bs.reverse

theorem length_beBytes (k n : Nat) : (beBytes k n).length = k := by
  rw [beBytes, List.length_reverse, length_leBytes]

theorem beValue_beBytes {k n : Nat} (h : n < 256 ^ k) : beValue (beBytes k n) = n := by
  rw [beValue, beBytes, List.reverse_reverse, leValue_leBytes h]

theorem beValue_lt (bs : List Byte) : beValue bs < 256 ^ bs.length := by
  rw [beValue, ← List.length_reverse]
  exact leValue_lt _

end Concrete
