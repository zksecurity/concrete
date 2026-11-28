import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Bit lemmas for the packed SHA3 state

`Nat.testBit` of the operations used by `Concrete.Sha3`, written with the function names that
appear there (`Nat.land`, `Nat.shiftLeft`, ...), and a few structured descriptions of the masks:
`blk` (periodic blocks of ones) and `psum` (sums of powers of two, used as multipliers).
-/

namespace Concrete.Sha3Spec

@[simp] theorem testBit_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

@[simp] theorem testBit_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

@[simp] theorem testBit_nxor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

@[simp] theorem testBit_shl (a n i : Nat) :
    (Nat.shiftLeft a n).testBit i = (decide (n ≤ i) && a.testBit (i - n)) :=
  Nat.testBit_shiftLeft a

@[simp] theorem testBit_shr (a n i : Nat) : (Nat.shiftRight a n).testBit i = a.testBit (i + n) := by
  rw [Nat.add_comm]; exact Nat.testBit_shiftRight a

/-- Normalising positions: `a + b - c` with numerals `b ≥ c`. -/
theorem add_sub_lit (a b c : Nat) (h : c ≤ b) : a + b - c = a + (b - c) := Nat.add_sub_assoc h a

/-- Adding numbers without common bits is taking their union. -/
theorem add_eq_or_of_and_eq_zero {a b : Nat} (h : a &&& b = 0) : a + b = a ||| b := by
  have ha : a < 2 ^ (a + b + 1) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by decide) (by omega))
  have hb : b < 2 ^ (a + b + 1) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by decide) (by omega))
  have hand : BitVec.ofNat (a + b + 1) a &&& BitVec.ofNat (a + b + 1) b = 0#(a + b + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h]
  have h1 := BitVec.toNat_add_of_and_eq_zero hand
  have h2 := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hand)
  rw [h1, BitVec.toNat_or] at h2
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h2

/-! ## Periodic masks -/

/-- `n` blocks of `ln` ones, one every `st` bits. -/
def blk (st ln : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (2 ^ ln - 1) ||| (blk st ln n <<< st)

theorem testBit_blk {st ln : Nat} (h : ln ≤ st) (n i : Nat) :
    (blk st ln n).testBit i = decide (i % st < ln ∧ i < st * n) := by
  induction n generalizing i with
  | zero => simp [blk]
  | succ n ih =>
    rw [blk, Nat.testBit_or, Nat.testBit_shiftLeft, ih, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < st
    · rw [Nat.mod_eq_of_lt hi]
      have : st ≤ st * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      by_cases hl : i < ln <;> simp [hl] <;> omega
    · have hm : (i - st) % st = i % st := by
        rw [← Nat.mod_eq_sub_mod (Nat.le_of_not_lt hi)]
      rw [hm, Nat.mul_succ]
      have : ¬ i < ln := by omega
      simp only [this, decide_false, Bool.false_or, ge_iff_le, Nat.le_of_not_lt hi, decide_true,
        Bool.true_and, decide_eq_decide]
      omega

theorem testBit_blk_shl {st ln : Nat} (h : ln ≤ st) (n k i : Nat) :
    (blk st ln n <<< k).testBit i = decide (k ≤ i ∧ (i - k) % st < ln ∧ i - k < st * n) := by
  rw [Nat.testBit_shiftLeft, testBit_blk h]
  by_cases hk : k ≤ i <;> simp [hk]

/-! ## Multiplying by a sum of powers of two -/

/-- `∑ 2 ^ d` over the list. -/
def psum : List Nat → Nat
  | [] => 0
  | d :: ds => 2 ^ d + psum ds

/-- Multiplying by `∑ 2 ^ d` places a copy of `a` at each shift `d`; when no two copies share a
bit the product is their union. -/
theorem testBit_mul_psum (a : Nat) (ds : List Nat)
    (hdisj : ds.Pairwise fun d e => ∀ j, d ≤ j → e ≤ j → a.testBit (j - d) = true →
      a.testBit (j - e) = false) (i : Nat) :
    (a * psum ds).testBit i = ds.any fun d => decide (d ≤ i) && a.testBit (i - d) := by
  induction ds generalizing i with
  | nil => simp [psum]
  | cons d ds ih =>
    rw [List.pairwise_cons] at hdisj
    have ih' := ih hdisj.2
    have hand : a * 2 ^ d &&& a * psum ds = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_mul_two_pow, ih', Nat.zero_testBit]
      cases hd : decide (d ≤ j) <;> cases ha : a.testBit (j - d) <;> simp only [Bool.false_and,
        Bool.and_false, Bool.true_and, Bool.and_true]
      rw [List.any_eq_false]
      intro e he
      have hdj : d ≤ j := of_decide_eq_true hd
      cases hej : decide (e ≤ j)
      · simp
      · simp [hdisj.1 e he j hdj (of_decide_eq_true hej) ha]
    rw [psum, Nat.mul_add, add_eq_or_of_and_eq_zero hand, Nat.testBit_or, Nat.testBit_mul_two_pow,
      ih', List.any_cons]

end Concrete.Sha3Spec
