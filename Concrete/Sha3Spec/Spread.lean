import Concrete.Sha3Spec.Lanes

/-!
# Spreading and closing up bits

`packBlock` spreads a 1088-bit block to stride 25 and folds the lanes into place modulo
`2 ^ 1599 - 1`; `digest` gathers four lanes and closes them up to stride 1. Each step keeps
the bits in blocks of `ln` every `st` positions, described by `inv`.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

/-- Bits `B 0, B 1, ..., B (N - 1)` in blocks of `ln`, one block every `st` positions. -/
def inv (st ln N : Nat) (B : Nat → Bool) (i : Nat) : Bool :=
  decide (i % st < ln ∧ ln * (i / st) + i % st < N) && B (ln * (i / st) + i % st)

theorem testBit_spreadStep (x sh m i : Nat) :
    (Sha3.spreadStep x sh m).testBit i =
      ((x.testBit i || (decide (sh ≤ i) && x.testBit (i - sh))) && m.testBit i) := by
  simp [Sha3.spreadStep]

theorem testBit_compactStep (x sh m i : Nat) :
    (Sha3.compactStep x sh m).testBit i = ((x.testBit i || x.testBit (i + sh)) && m.testBit i) := by
  simp only [Sha3.compactStep, testBit_land, testBit_lor, testBit_shr]

/-- One step of spreading or closing up, for given numbers. -/
macro "step_tac " hx:ident st:num : tactic => `(tactic| (
  intro i
  rcases Nat.mod_two_eq_zero_or_one (i / $st) with hpar | hpar <;>
  simp (disch := omega) only [testBit_spreadStep, testBit_compactStep, $hx:ident, inv,
    Nat.testBit_or, testBit_blk, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] <;>
  bits_simp <;> split_decides <;> unify_bits))

theorem spread10 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 51200 2048 1088 B i) :
    ∀ i, (Sha3.spreadStep x 24576 (blk 25600 1024 1 ||| ((2 ^ 64 - 1) <<< 25600))).testBit i = inv 25600 1024 1088 B i := by
  step_tac hx 25600

theorem spread9 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 25600 1024 1088 B i) :
    ∀ i, (Sha3.spreadStep x 12288 (blk 12800 512 2 ||| ((2 ^ 64 - 1) <<< 25600))).testBit i = inv 12800 512 1088 B i := by
  step_tac hx 12800

theorem spread8 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 12800 512 1088 B i) :
    ∀ i, (Sha3.spreadStep x 6144 (blk 6400 256 4 ||| ((2 ^ 64 - 1) <<< 25600))).testBit i = inv 6400 256 1088 B i := by
  step_tac hx 6400

theorem spread7 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 6400 256 1088 B i) :
    ∀ i, (Sha3.spreadStep x 3072 (blk 3200 128 8 ||| ((2 ^ 64 - 1) <<< 25600))).testBit i = inv 3200 128 1088 B i := by
  step_tac hx 3200

theorem spread6 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 3200 128 1088 B i) :
    ∀ i, (Sha3.spreadStep x 1536 (blk 1600 64 17)).testBit i = inv 1600 64 1088 B i := by
  step_tac hx 1600

theorem spread5 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 1600 64 1088 B i) :
    ∀ i, (Sha3.spreadStep x 768 (blk 800 32 34)).testBit i = inv 800 32 1088 B i := by
  step_tac hx 800

theorem spread4 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 800 32 1088 B i) :
    ∀ i, (Sha3.spreadStep x 384 (blk 400 16 68)).testBit i = inv 400 16 1088 B i := by
  step_tac hx 400

theorem spread3 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 400 16 1088 B i) :
    ∀ i, (Sha3.spreadStep x 192 (blk 200 8 136)).testBit i = inv 200 8 1088 B i := by
  step_tac hx 200

theorem spread2 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 200 8 1088 B i) :
    ∀ i, (Sha3.spreadStep x 96 (blk 100 4 272)).testBit i = inv 100 4 1088 B i := by
  step_tac hx 100

theorem spread1 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 100 4 1088 B i) :
    ∀ i, (Sha3.spreadStep x 48 (blk 50 2 544)).testBit i = inv 50 2 1088 B i := by
  step_tac hx 50

theorem spread0 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 50 2 1088 B i) :
    ∀ i, (Sha3.spreadStep x 24 (blk 25 1 1088)).testBit i = inv 25 1 1088 B i := by
  step_tac hx 25

theorem compact0 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 25 1 256 B i) :
    ∀ i, (Sha3.compactStep x 24 (blk 50 2 128)).testBit i = inv 50 2 256 B i := by
  step_tac hx 25

theorem compact1 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 50 2 256 B i) :
    ∀ i, (Sha3.compactStep x 48 (blk 100 4 64)).testBit i = inv 100 4 256 B i := by
  step_tac hx 50

theorem compact2 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 100 4 256 B i) :
    ∀ i, (Sha3.compactStep x 96 (blk 200 8 32)).testBit i = inv 200 8 256 B i := by
  step_tac hx 100

theorem compact3 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 200 8 256 B i) :
    ∀ i, (Sha3.compactStep x 192 (blk 400 16 16)).testBit i = inv 400 16 256 B i := by
  step_tac hx 200

theorem compact4 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 400 16 256 B i) :
    ∀ i, (Sha3.compactStep x 384 (blk 800 32 8)).testBit i = inv 800 32 256 B i := by
  step_tac hx 400

theorem compact5 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 800 32 256 B i) :
    ∀ i, (Sha3.compactStep x 768 (blk 1600 64 4)).testBit i = inv 1600 64 256 B i := by
  step_tac hx 800

theorem compact6 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 1600 64 256 B i) :
    ∀ i, (Sha3.compactStep x 1536 (blk 3200 128 2)).testBit i = inv 3200 128 256 B i := by
  step_tac hx 1600

theorem compact7 (x : Nat) (B : Nat → Bool) (hx : ∀ i, x.testBit i = inv 3200 128 256 B i) :
    ∀ i, (Sha3.compactStep x 3072 (blk 6400 256 1)).testBit i = inv 6400 256 256 B i := by
  step_tac hx 3200

end Concrete.Sha3Spec
