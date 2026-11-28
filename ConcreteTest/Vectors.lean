import Concrete

/-!
# Fixed digests

Expected values computed independently of this library with a standard SHA3-256
implementation: SHA3-256 of byte strings around the 136-byte block boundaries, and tree digests,
where a leaf hashes `0x00 ‖ bytes` and a node hashes `0x01 ‖ d₁ ‖ … ‖ dₖ`.
-/

namespace ConcreteTest.Vectors

open Concrete

/-- Bytes `(131 * i + 7) % 256`. -/
def pattern (n : Nat) : List Byte := (List.range n).map fun i => BitVec.ofNat 8 (131 * i + 7)

-- SHA3-256 of pattern 0
example : toHex (sha3 (pattern 0)) =
    "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a" := by decide +kernel

-- SHA3-256 of pattern 1
example : toHex (sha3 (pattern 1)) =
    "5223f7670b3b9ba04f57d477478ae77a58190d89f21da0b0be774735e23f9c96" := by decide +kernel

-- SHA3-256 of pattern 2
example : toHex (sha3 (pattern 2)) =
    "c07b0d82cb25714f1ddea6b7bed34d2898d2abfa261f4ebab15a3e4750108a00" := by decide +kernel

-- SHA3-256 of pattern 31
example : toHex (sha3 (pattern 31)) =
    "8e25b8def3e9bb8f0db4232a3eddac8d29f9a9ca077a4c793cb6f44dd672a6ed" := by decide +kernel

-- SHA3-256 of pattern 32
example : toHex (sha3 (pattern 32)) =
    "e458fca9ae4c7c3ecaf0b194e6b8e7f10dbfd091a3a4efd846a5e4defa6d0c36" := by decide +kernel

-- SHA3-256 of pattern 33
example : toHex (sha3 (pattern 33)) =
    "1405cb0058f94b9b361c1427f1b9cab7088ce6a9ddfca5cca35a5c136c62a9d3" := by decide +kernel

-- SHA3-256 of pattern 134
example : toHex (sha3 (pattern 134)) =
    "efff4c314aa2b8d05e38eb4d98a7100fb45de21f56b8f26669c663f929e233ac" := by decide +kernel

-- SHA3-256 of pattern 135
example : toHex (sha3 (pattern 135)) =
    "bdc755cae86f329a1d266ef115046bc6d7ba1a5ed5c2cf0f0e1fd5828b2346cd" := by decide +kernel

-- SHA3-256 of pattern 136
example : toHex (sha3 (pattern 136)) =
    "f2c64612923dca6e03bfc83134e18c3af83e9e71f1fa28c4638780f418d57f44" := by decide +kernel

-- SHA3-256 of pattern 137
example : toHex (sha3 (pattern 137)) =
    "b9ff77742a40375c98daa756997e312c3294822b3c98b0e2663a1ee8b6d80dfc" := by decide +kernel

-- SHA3-256 of pattern 270
example : toHex (sha3 (pattern 270)) =
    "f96fd213ae6705e78b7fd66898e3273d464d6c7ef341c03ba82c42f70f0e5449" := by decide +kernel

-- SHA3-256 of pattern 271
example : toHex (sha3 (pattern 271)) =
    "e2cc662288efed05eed5ffd9211b38bac4d5203091ee93abe1c05cebd023a9ad" := by decide +kernel

-- SHA3-256 of pattern 272
example : toHex (sha3 (pattern 272)) =
    "b448f0b0d711837a118ac7c5183c4413a56ae4ec74289d5be32f918af5e62c3b" := by decide +kernel

-- SHA3-256 of pattern 273
example : toHex (sha3 (pattern 273)) =
    "071e1c6cf1a48f8b2b5f05abb108e0b7fc0d280146e9c03d7aec9d88d8bca95a" := by decide +kernel

-- SHA3-256 of pattern 407
example : toHex (sha3 (pattern 407)) =
    "268f4f0b2553e8f78ab5264146ac2f160fc4a1f975f9df03a64801c7f9e1795b" := by decide +kernel

-- SHA3-256 of pattern 408
example : toHex (sha3 (pattern 408)) =
    "979d1e7cfa2d64a8928499fc36264f22003d291a00a84134f572514410e7242a" := by decide +kernel

-- SHA3-256 of pattern 409
example : toHex (sha3 (pattern 409)) =
    "a3f866e4ce7900b91d6a496f5b3ddc8dc2d4c94a7ae1dff11ba6417c9b49ef01" := by decide +kernel

-- SHA3-256 of pattern 1024
example : toHex (sha3 (pattern 1024)) =
    "2f1570818a93c5ca5345fb1f22fd32f912445d05c21f5cb2eadacc96b317b1f9" := by decide +kernel

-- SHA3-256 of zeros 136
example : toHex (sha3 (List.replicate 136 0)) =
    "e772c9cf9eb9c991cdfcf125001b454fdbc0a95f188d1b4c844aa032ad6e075e" := by decide +kernel

-- SHA3-256 of ones 137
example : toHex (sha3 (List.replicate 137 255)) =
    "93ba3e925999835e5b402ed8eb2617eb1a6242f22ffad4a7b644a6fece4e979e" := by decide +kernel

-- SHA3-256 of one then 136 zeros
example : toHex (sha3 (1 :: List.replicate 136 0)) =
    "2765bea2a531a69dd859f5d0095f5f9805a6b0a4328e7790e671c2db1627fc14" := by decide +kernel

-- empty leaf
example : toHex (Tree.digest (.leaf [])) =
    "5d53469f20fef4f8eab52b88044ede69c77a6a68a60728609fc4a65ff531e7d0" := by decide +kernel

-- leaf 00
example : toHex (Tree.digest (.leaf [0])) =
    "762ba6a3d9312bf3e6dc71e74f34208e889fc44e6ff400724deecfeda7d5b3ce" := by decide +kernel

-- empty node
example : toHex (Tree.digest (.node [])) =
    "2767f15c8af2f2c7225d5273fdd683edc714110a987d1054697c348aed4e6cc7" := by decide +kernel

-- node of an empty leaf
example : toHex (Tree.digest (.node [.leaf []])) =
    "13633e7394a56a0e771a6bc938920f36b640e229e5f3bd9fdaed38015c7fdc6b" := by decide +kernel

-- node of an empty node
example : toHex (Tree.digest (.node [.node []])) =
    "5f2585dbf6fe35c93cacb995086b18defb027f89dcf684f93a90e346ba9e53f5" := by decide +kernel

-- children in order
example : toHex (Tree.digest (.node [.leaf [1, 2, 3], .leaf [4]])) =
    "d774f3f2011007570c6d28e6ee41a02d1c699f8a409da07feadd784f944dadd0" := by decide +kernel

-- children reversed
example : toHex (Tree.digest (.node [.leaf [4], .leaf [1, 2, 3]])) =
    "c15f08de70ebca2d4661383341b64892aa19e66ee581ffe91d95841241bc9d39" := by decide +kernel

-- nested
example : toHex (Tree.digest (.node [.node [.leaf [1, 2, 3], .leaf [4]], .leaf [4]])) =
    "ee0c7bdd0830496dbc98de55aa1c3ba7f2f15719a6e3bf948c9972e26c5f3fe3" := by decide +kernel

-- leaf of 300 bytes
example : toHex (Tree.digest (.leaf (pattern 300))) =
    "858c046fd30ba53ca0b065d1cc35096ca3abe5b60d9c88af046e7cf065dbe3f9" := by decide +kernel

-- seventeen children
example : toHex (Tree.digest (.node ((List.range 17).map fun i => .leaf [BitVec.ofNat 8 i]))) =
    "576397707d4def3de1568ee2ffb5ef0ce31078298c8e879a2606d052cd4a14d4" := by decide +kernel

-- number 0
example : toHex (Tree.digest (Tree.ofNat 0)) =
    "5d53469f20fef4f8eab52b88044ede69c77a6a68a60728609fc4a65ff531e7d0" := by decide +kernel

-- number 255
example : toHex (Tree.digest (Tree.ofNat 255)) =
    "17709a2e0d4734ada82a5f7042e459c726ed979924216b5eedc769422d6558cf" := by decide +kernel

-- number 256
example : toHex (Tree.digest (Tree.ofNat 256)) =
    "c071a92a8fd2403faf107a10ea2b2524296241894869d96a77031e3a804721e4" := by decide +kernel

-- number 2^512
example : toHex (Tree.digest (Tree.ofNat (2 ^ 512))) =
    "b0c933756327a47b801ef8868df8a740ce2082d625e187328bb76b038fc35e24" := by decide +kernel

end ConcreteTest.Vectors
