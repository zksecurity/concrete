import Concrete.Sha3Spec.RhoPi

/-! # ρ and π, lane by lane -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

theorem rhoPi_00 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z) = s.testBit (25 * (z)) := by
  rhopi_lane s

theorem rhoPi_01 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 5) = s.testBit (25 * ((z + 36) % 64) + 3) := by
  rhopi_lane s

theorem rhoPi_02 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 10) = s.testBit (25 * ((z + 63) % 64) + 1) := by
  rhopi_lane s

theorem rhoPi_03 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 15) = s.testBit (25 * ((z + 37) % 64) + 4) := by
  rhopi_lane s

theorem rhoPi_04 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 20) = s.testBit (25 * ((z + 2) % 64) + 2) := by
  rhopi_lane s

theorem rhoPi_10 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 1) = s.testBit (25 * ((z + 20) % 64) + 6) := by
  rhopi_lane s

theorem rhoPi_11 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 6) = s.testBit (25 * ((z + 44) % 64) + 9) := by
  rhopi_lane s

theorem rhoPi_12 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 11) = s.testBit (25 * ((z + 58) % 64) + 7) := by
  rhopi_lane s

theorem rhoPi_13 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 16) = s.testBit (25 * ((z + 28) % 64) + 5) := by
  rhopi_lane s

theorem rhoPi_14 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 21) = s.testBit (25 * ((z + 9) % 64) + 8) := by
  rhopi_lane s

end Concrete.Sha3Spec
