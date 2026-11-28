import Concrete.Sha3
import Concrete.Sha3Spec.Masks
import Concrete.Sha3Spec.Tactic
import Wychelean.Permutations.Keccak.Properties

/-!
# Lanes of the packed state

`unpack` reads the Keccak state out of the packed natural number, and each step of the
specification is stated at one lane, with natural-number indices.
`bits_simp` is the simplification set used on the packed side.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

/-- The Keccak state packed in `s`: bit `z` of lane `(x, y)` is bit `25 * z + 5 * y + x`. -/
def unpack (s : Nat) : State .w1600 :=
  Vector.ofFn fun x => Vector.ofFn fun y =>
    BitVec.ofBitsLE (Vector.ofFn fun (z : Fin 64) => s.testBit (25 * z + 5 * y + x))

theorem getLsbD_unpack (s x y z : Nat) (hx : x < 5) (hy : y < 5) :
    ((unpack s)[x][y]).getLsbD z = (decide (z < 64) && s.testBit (25 * z + 5 * y + x)) := by
  by_cases hz : z < 64
  · simp [unpack, hz, BitVec.getLsbD_ofBitsLE _ _ hz]
  · simp only [hz, decide_false, Bool.false_and]
    exact BitVec.getLsbD_of_ge _ _ (by show 64 ≤ z; omega)

theorem unpack_ext {A B : State .w1600}
    (h : ∀ x y z, x < 5 → y < 5 → z < 64 → (A[x]!)[y]!.getLsbD z = (B[x]!)[y]!.getLsbD z) :
    A = B := by
  refine Vector.ext fun x hx => Vector.ext fun y hy => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  have := h x y z hx hy hz
  simpa [hx, hy] using this


/-! ## The specification's steps, at one lane -/

def colp (A : State .w1600) (x : Nat) (hx : x < 5) : Lane .w1600 :=
  A[x][0] ^^^ A[x][1] ^^^ A[x][2] ^^^ A[x][3] ^^^ A[x][4]

theorem theta_get (A : State .w1600) (x y : Nat) (hx : x < 5) (hy : y < 5) :
    (θ A)[x][y] = A[x][y] ^^^ (colp A ((x + 4) % 5) (Nat.mod_lt _ (by decide)) ^^^
      (colp A ((x + 1) % 5) (Nat.mod_lt _ (by decide))).rotateLeft 1) := by
  have h1 : (5 - ((1 : Fin 5) : Nat) + x) % 5 = (x + 4) % 5 := by simp; omega
  simp only [θ, Vector.getElem_ofFn, colp, Fin.getElem_fin, Fin.val_add, Fin.val_sub, h1]
  rfl

theorem chi_get (A : State .w1600) (x y : Nat) (hx : x < 5) (hy : y < 5) :
    (χ A)[x][y] = A[x][y] ^^^ (~~~A[(x + 1) % 5][y] &&& A[(x + 2) % 5][y]) := by
  simp only [χ, Vector.getElem_ofFn, Fin.getElem_fin, Fin.val_add]
  rfl

theorem iota_get (i : Int) (A : State .w1600) (x y : Nat) (hx : x < 5) (hy : y < 5) :
    (ι i A)[x][y] = if x = 0 ∧ y = 0 then A[x][y] ^^^ ι.RC .w1600 i else A[x][y] := by
  simp only [ι, Vector.getElem_ofFn, Fin.getElem_fin, Fin.ext_iff, Fin.val_zero]

theorem rhopi_get (A : State .w1600) (x y : Nat) (hx : x < 5) (hy : y < 5) :
    (π (ρ A))[x][y] =
      A[(x + 3 * y) % 5][x].rotateLeft (ρ.Offsets[(x + 3 * y) % 5]'(Nat.mod_lt _ (by decide)))[x] := by
  have h1 : (x + ((3 : Fin 5) : Nat) * y % 5) % 5 = (x + 3 * y) % 5 := by simp; omega
  simp only [π, ρ, Vector.getElem_ofFn, Fin.getElem_fin, Fin.val_add, Fin.val_mul, h1]

theorem getLsbD_rotateLeft64 (v : Lane .w1600) (r z : Nat) :
    (v.rotateLeft r).getLsbD z = (decide (z < 64) && v.getLsbD ((z + 64 - r % 64) % 64)) := by
  rw [BitVec.getLsbD_rotateLeft]
  change (if z < r % 64 then v.getLsbD (64 - r % 64 + z) else decide (z < 64) && v.getLsbD (z - r % 64)) = _
  have : r % 64 < 64 := Nat.mod_lt _ (by decide)
  split
  · rw [show (z + 64 - r % 64) % 64 = 64 - r % 64 + z by omega, decide_eq_true (by omega),
      Bool.true_and]
  · by_cases hz : z < 64
    · rw [show (z + 64 - r % 64) % 64 = z - r % 64 by omega]
    · simp [hz]

theorem getLsbD_ite {n : Nat} (c : Prop) [Decidable c] (a b : BitVec n) (i : Nat) :
    (if c then a else b).getLsbD i = if c then a.getLsbD i else b.getLsbD i := by
  split <;> rfl

@[simp] theorem mul25_div (z : Nat) : 25 * z / 25 = z := by omega

/-- Simplification set for the packed side, with arithmetic side conditions left to omega. -/
macro "bits_simp" : tactic => `(tactic| try simp (disch := omega) only [decide_eq_true,
  decide_eq_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false,
  Bool.false_or, Bool.not_true, Bool.not_false, Bool.xor_false, Bool.false_xor, Bool.xor_true,
  Bool.true_xor, Nat.add_assoc, add_sub_lit, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod,
  Nat.reduceMul, Nat.add_zero, Nat.zero_add, Nat.mul_zero, mul25_div, Nat.sub_zero, ↓reduceIte, Nat.reduceEqDiff, and_true, and_false,
  true_and, false_and])

theorem fold_testBit (t i : Nat) :
    (Sha3.fold t).testBit i = (decide (i < 1600) && (t.testBit i || t.testBit (i + 1600))) := by
  rw [Sha3.fold, m0, testBit_land, testBit_lor, testBit_shr, Nat.testBit_two_pow_sub_one,
    Bool.and_comm]

end Concrete.Sha3Spec
