import Concrete

/-!
# Fixed digests

Expected values computed independently of this library with a standard SHA3-256
implementation: SHA3-256 of byte strings around the 136-byte block boundaries, and tree digests,
where a leaf hashes `len ‖ 0x00 ‖ bytes` and a node hashes `len ‖ 0x01 ‖ d₁ ‖ … ‖ dₖ`, `len` being
the payload length in 8 bytes, highest first.
-/

namespace ConcreteTest.Vectors

open Concrete

/-- Bytes `(131 * i + 7) % 256`. -/
def pattern (n : Nat) : List Byte := (List.range n).map fun i => BitVec.ofNat 8 (131 * i + 7)

-- SHA3-256 of pattern 0
example : sha3 (pattern 0) =
    0xa7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a := by decide +kernel

-- SHA3-256 of pattern 1
example : sha3 (pattern 1) =
    0x5223f7670b3b9ba04f57d477478ae77a58190d89f21da0b0be774735e23f9c96 := by decide +kernel

-- SHA3-256 of pattern 2
example : sha3 (pattern 2) =
    0xc07b0d82cb25714f1ddea6b7bed34d2898d2abfa261f4ebab15a3e4750108a00 := by decide +kernel

-- SHA3-256 of pattern 31
example : sha3 (pattern 31) =
    0x8e25b8def3e9bb8f0db4232a3eddac8d29f9a9ca077a4c793cb6f44dd672a6ed := by decide +kernel

-- SHA3-256 of pattern 32
example : sha3 (pattern 32) =
    0xe458fca9ae4c7c3ecaf0b194e6b8e7f10dbfd091a3a4efd846a5e4defa6d0c36 := by decide +kernel

-- SHA3-256 of pattern 33
example : sha3 (pattern 33) =
    0x1405cb0058f94b9b361c1427f1b9cab7088ce6a9ddfca5cca35a5c136c62a9d3 := by decide +kernel

-- SHA3-256 of pattern 134
example : sha3 (pattern 134) =
    0xefff4c314aa2b8d05e38eb4d98a7100fb45de21f56b8f26669c663f929e233ac := by decide +kernel

-- SHA3-256 of pattern 135
example : sha3 (pattern 135) =
    0xbdc755cae86f329a1d266ef115046bc6d7ba1a5ed5c2cf0f0e1fd5828b2346cd := by decide +kernel

-- SHA3-256 of pattern 136
example : sha3 (pattern 136) =
    0xf2c64612923dca6e03bfc83134e18c3af83e9e71f1fa28c4638780f418d57f44 := by decide +kernel

-- SHA3-256 of pattern 137
example : sha3 (pattern 137) =
    0xb9ff77742a40375c98daa756997e312c3294822b3c98b0e2663a1ee8b6d80dfc := by decide +kernel

-- SHA3-256 of pattern 270
example : sha3 (pattern 270) =
    0xf96fd213ae6705e78b7fd66898e3273d464d6c7ef341c03ba82c42f70f0e5449 := by decide +kernel

-- SHA3-256 of pattern 271
example : sha3 (pattern 271) =
    0xe2cc662288efed05eed5ffd9211b38bac4d5203091ee93abe1c05cebd023a9ad := by decide +kernel

-- SHA3-256 of pattern 272
example : sha3 (pattern 272) =
    0xb448f0b0d711837a118ac7c5183c4413a56ae4ec74289d5be32f918af5e62c3b := by decide +kernel

-- SHA3-256 of pattern 273
example : sha3 (pattern 273) =
    0x071e1c6cf1a48f8b2b5f05abb108e0b7fc0d280146e9c03d7aec9d88d8bca95a := by decide +kernel

-- SHA3-256 of pattern 407
example : sha3 (pattern 407) =
    0x268f4f0b2553e8f78ab5264146ac2f160fc4a1f975f9df03a64801c7f9e1795b := by decide +kernel

-- SHA3-256 of pattern 408
example : sha3 (pattern 408) =
    0x979d1e7cfa2d64a8928499fc36264f22003d291a00a84134f572514410e7242a := by decide +kernel

-- SHA3-256 of pattern 409
example : sha3 (pattern 409) =
    0xa3f866e4ce7900b91d6a496f5b3ddc8dc2d4c94a7ae1dff11ba6417c9b49ef01 := by decide +kernel

-- SHA3-256 of pattern 1024
example : sha3 (pattern 1024) =
    0x2f1570818a93c5ca5345fb1f22fd32f912445d05c21f5cb2eadacc96b317b1f9 := by decide +kernel

-- SHA3-256 of zeros 136
example : sha3 (List.replicate 136 0) =
    0xe772c9cf9eb9c991cdfcf125001b454fdbc0a95f188d1b4c844aa032ad6e075e := by decide +kernel

-- SHA3-256 of ones 137
example : sha3 (List.replicate 137 255) =
    0x93ba3e925999835e5b402ed8eb2617eb1a6242f22ffad4a7b644a6fece4e979e := by decide +kernel

-- SHA3-256 of one then 136 zeros
example : sha3 (1 :: List.replicate 136 0) =
    0x2765bea2a531a69dd859f5d0095f5f9805a6b0a4328e7790e671c2db1627fc14 := by decide +kernel

-- empty leaf
example : Tree.digest? (.leaf []) =
    some 0xa8d09c0cea22ae3e1d85788ed488e3b16d32bf23f1e9c2566d83bfdb792cc12f := by decide +kernel

-- leaf 00
example : Tree.digest? (.leaf [0]) =
    some 0x4d36bacf11cd65e2f60392a28a45278586e0fc3df3987fe94ee91b76ecaa0eaa := by decide +kernel

-- empty node
example : Tree.digest? (.node []) =
    some 0xc7000a54775fae311fae6f33444a41d5a6d0046a8f12ea8dd3484ec0a0c70f73 := by decide +kernel

-- node of an empty leaf
example : Tree.digest? (.node [.leaf []]) =
    some 0x52191f64f9ed18a01cf17ed819d62f155766450f496df192fd06f20e5d6d6428 := by decide +kernel

-- node of an empty node
example : Tree.digest? (.node [.node []]) =
    some 0x342e4d82552b7083fe190f6100b913954745575b662abffb636f3f81a031739a := by decide +kernel

-- children in order
example : Tree.digest? (.node [.leaf [1, 2, 3], .leaf [4]]) =
    some 0x88d7bebba467665f46c01e6fd165bb1795b190fc81be1852b39f6a1ad56cb1da := by decide +kernel

-- children reversed
example : Tree.digest? (.node [.leaf [4], .leaf [1, 2, 3]]) =
    some 0xbf6e020f266d124aca0de693c429f38be05519cb877647a313a6dcfe662fedf8 := by decide +kernel

-- nested
example : Tree.digest? (.node [.node [.leaf [1, 2, 3], .leaf [4]], .leaf [4]]) =
    some 0x5f0eb8c29f5d96ae8216513ddc69727e8f8c384eec7f405c0f9f5b6756637fa4 := by decide +kernel

-- leaf of 300 bytes
example : Tree.digest? (.leaf (pattern 300)) =
    some 0x8f0e8cf72e13a8d206ca61cfe804a62a2caa04c4c41d736c48e92df75abc51d9 := by decide +kernel

-- leaf of 127 bytes: its message fills one block
example : Tree.digest? (.leaf (pattern 127)) =
    some 0x7c4d454b209670f6f4b7606ce7c1bc5b591169bffedc51a4f87b971fc8882354 := by decide +kernel

-- seventeen children
example : Tree.digest? (.node ((List.range 17).map fun i => .leaf [BitVec.ofNat 8 i])) =
    some 0xd63de42f4693e21088277220e0a9936319129807c657c2312ca7550483648d0e := by decide +kernel

end ConcreteTest.Vectors
