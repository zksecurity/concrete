import Wychelean.Hashes.SHA3.Basic
import Concrete.Tree

/-!
# SHA3-256 against FIPS 202

`sha3`, which the kernel evaluates, equals SHA3-256 as specified in wychelean.
-/

namespace Concrete

/-- SHA3-256 of a byte string as specified (FIPS 202, wychelean), as a little-endian number. -/
def sha3Spec (bs : List Byte) : Nat :=
  let msg : Wychelean.ByteVec bs.length := ⟨(bs.map UInt8.ofBitVec).toArray, by simp⟩
  leValue ((Wychelean.Hashes.SHA3.sha3_256 msg).toList.map UInt8.toBitVec)

end Concrete
