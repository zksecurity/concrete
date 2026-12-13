import Concrete.Sha3Spec.Spread
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Packing a block and reading the digest

`packBlock` spreads the block to stride 25 (`Spread`) and then reduces modulo `2 ^ 1599 - 1`,
which folds the 1600-bit lanes onto each other: `lf` does the same fold explicitly.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

/-! ## Folding lanes modulo `2 ^ 1599 - 1` -/

/-- Fold `n` consecutive 1600-bit pieces onto each other, piece `p` shifted by `p`. -/
def lf : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 ^ 1600 + 2 * lf n (x / 2 ^ 1600)

set_option exponentiation.threshold 1600 in
theorem mod_lf (n x : Nat) (hx : x < 2 ^ (1600 * n)) :
    x % (2 ^ 1599 - 1) = lf n x % (2 ^ 1599 - 1) := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this; simp [lf]
  | succ n ih =>
    have hq : x / 2 ^ 1600 < 2 ^ (1600 * n) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
      rwa [show 1600 * n + 1600 = 1600 * (n + 1) by ring]
    have hsplit : x = (x % 2 ^ 1600 + 2 * (x / 2 ^ 1600)) +
        (2 ^ 1599 - 1) * (2 * (x / 2 ^ 1600)) := by
      have h1 := Nat.mod_add_div x (2 ^ 1600)
      have h2 : (2 : Nat) ^ 1600 = 2 * 2 ^ 1599 := by rw [Nat.pow_succ, Nat.mul_comm]
      have hP : 1 ≤ 2 ^ 1599 := Nat.one_le_two_pow
      generalize 2 ^ 1599 = P at hP h2
      rw [h2] at h1 ⊢
      have h3 : (P - 1) * (2 * (x / (2 * P))) + 2 * (x / (2 * P)) = P * (2 * (x / (2 * P))) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hP]
      have h4 : 2 * P * (x / (2 * P)) = P * (2 * (x / (2 * P))) := by ring
      omega
    have key : x ≡ x % 2 ^ 1600 + 2 * lf n (x / 2 ^ 1600) [MOD 2 ^ 1599 - 1] := by
      calc x = (x % 2 ^ 1600 + 2 * (x / 2 ^ 1600)) + (2 ^ 1599 - 1) * (2 * (x / 2 ^ 1600)) :=
            hsplit
        _ ≡ x % 2 ^ 1600 + 2 * (x / 2 ^ 1600) [MOD 2 ^ 1599 - 1] := by
            simp [Nat.ModEq]
        _ ≡ x % 2 ^ 1600 + 2 * lf n (x / 2 ^ 1600) [MOD 2 ^ 1599 - 1] :=
            Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (ih _ hq))
    exact key

theorem testBit_two_mul (x i : Nat) : (2 * x).testBit i = (decide (1 ≤ i) && x.testBit (i - 1)) := by
  rw [Nat.mul_comm, show x * 2 = x * 2 ^ 1 from rfl, Nat.testBit_mul_two_pow]

theorem lf_testBit (n x : Nat) (hn : n ≤ 25) (hx : ∀ j, j % 25 ≠ 0 → x.testBit j = false)
    (i : Nat) :
    (lf n x).testBit i =
      (decide (i % 25 < n ∧ i < 1600) && x.testBit (1600 * (i % 25) + 25 * (i / 25))) := by
  induction n generalizing x i with
  | zero => simp [lf]
  | succ n ih =>
    have hx' : ∀ j, j % 25 ≠ 0 → (x / 2 ^ 1600).testBit j = false := by
      intro j hj
      rw [Nat.testBit_div_two_pow]
      exact hx _ (by omega)
    have ih' := ih (x / 2 ^ 1600) (by omega) hx'
    have hand : x % 2 ^ 1600 &&& 2 * lf n (x / 2 ^ 1600) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit, testBit_two_mul, Nat.testBit_mod_two_pow, ih',
        Nat.testBit_div_two_pow]
      split_decides <;> (try simp (disch := omega) only [hx, Bool.and_false, Bool.false_and])
    rw [lf, add_eq_or_of_and_eq_zero hand, Nat.testBit_or, testBit_two_mul,
      Nat.testBit_mod_two_pow, ih', Nat.testBit_div_two_pow]
    split_decides <;> (try simp (disch := omega) only [hx, Bool.and_false, Bool.false_and,
      Bool.false_or, Bool.or_false]) <;> unify_bits

/-! ## `packBlock` -/

set_option exponentiation.threshold 1600 in
theorem init_spread (b : Nat) (hb : b < 2 ^ 1088) :
    ∀ i, b.testBit i = inv 51200 2048 1088 b.testBit i := by
  intro i
  unfold inv
  by_cases hi : i < 1088
  · rw [decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega
  · rw [decide_eq_false (by omega), Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))

set_option exponentiation.threshold 1600 in
/-- Bit `z` of lane `l` of a packed block is bit `64 * l + z` of the block. -/
theorem packBlock_testBit (b : Nat) (hb : b < 2 ^ 1088) (i : Nat) (hi : i < 1600) :
    (Sha3.packBlock b).testBit (25 * (i % 64) + i / 64) = (decide (i < 1088) && b.testBit i) := by
  rw [Sha3.packBlock, m49, m50, m51, m52, m53, m54, m55, m56, m57, m58, m59, m60]
  have hX := spread0 _ _ (spread1 _ _ (spread2 _ _ (spread3 _ _ (spread4 _ _ (spread5 _ _
    (spread6 _ _ (spread7 _ _ (spread8 _ _ (spread9 _ _ (spread10 _ _ (init_spread b hb)))))))))))
  generalize hXdef : Sha3.spreadStep _ 24 (blk 25 1 1088) = X at hX ⊢
  have hX0 : ∀ j, j % 25 ≠ 0 → X.testBit j = false := by
    intro j hj
    rw [hX, inv, decide_eq_false (by omega), Bool.false_and]
  have hXlt : X < 2 ^ (1600 * 17) := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    rw [hX, inv, decide_eq_false (by omega), Bool.false_and]
  have hlf : lf 17 X < 2 ^ 1599 - 1 := by
    have : lf 17 X < 2 ^ 1592 := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      rw [lf_testBit 17 X (by decide) hX0, decide_eq_false (by omega), Bool.false_and]
    have h7 : (2 : Nat) ^ 1599 = 2 ^ 7 * 2 ^ 1592 := by rw [← Nat.pow_add]
    have hP : 1 ≤ 2 ^ 1592 := Nat.one_le_two_pow
    generalize 2 ^ 1592 = P at this h7 hP
    rw [h7]
    omega
  change (X % (2 ^ 1599 - 1)).testBit _ = _
  have e1 : (25 * (i % 64) + i / 64) % 25 = i / 64 := by omega
  have e2 : (25 * (i % 64) + i / 64) / 25 = i % 64 := by omega
  have e3 : (1600 * (i / 64) + 25 * (i % 64)) % 25 = 0 := by omega
  have e4 : (1600 * (i / 64) + 25 * (i % 64)) / 25 = i := by omega
  rw [mod_lf 17 X hXlt, Nat.mod_eq_of_lt hlf,
    lf_testBit 17 X (by decide) hX0, hX, inv, e1, e2, e3, e4]
  by_cases h : i < 1088
  · rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true h]
    simp
  · rw [decide_eq_false (by omega), decide_eq_false h]
    simp

/-! ## `digest` -/

theorem digest_init (s : Nat) :
    ∀ i, (Nat.lor (Nat.lor (Nat.lor (Nat.land s (blk 25 1 64))
      (Nat.shiftLeft (Nat.land (Nat.shiftRight s 1) (blk 25 1 64)) 1600))
      (Nat.shiftLeft (Nat.land (Nat.shiftRight s 2) (blk 25 1 64)) 3200))
      (Nat.shiftLeft (Nat.land (Nat.shiftRight s 3) (blk 25 1 64)) 4800)).testBit i =
      inv 25 1 256 (fun k => s.testBit (25 * (k % 64) + k / 64)) i := by
  intro i
  rcases Nat.mod_two_eq_zero_or_one (i / 25) with hpar | hpar <;>
  simp (disch := omega) only [testBit_lor, testBit_land, testBit_shl, testBit_shr, testBit_blk,
    inv] <;>
  bits_simp <;> split_decides <;> unify_bits

/-- The digest is the low 256 bits of the first four lanes, in order. -/
theorem digest_testBit (s i : Nat) :
    (Sha3.digest s).testBit i = (decide (i < 256) && s.testBit (25 * (i % 64) + i / 64)) := by
  rw [Sha3.digest, m22, m66, m67, m68, m69, m70, m71, m72, m73]
  rw [compact7 _ _ (compact6 _ _ (compact5 _ _ (compact4 _ _ (compact3 _ _ (compact2 _ _
    (compact1 _ _ (compact0 _ _ (digest_init s))))))))]
  unfold inv
  by_cases h : i < 256
  · rw [decide_eq_true (by omega), decide_eq_true h, Bool.true_and, Bool.true_and]
    congr 1
    omega
  · rw [decide_eq_false (by omega), decide_eq_false h]
    simp

end Concrete.Sha3Spec
