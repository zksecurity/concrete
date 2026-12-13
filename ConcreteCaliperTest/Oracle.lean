import ConcreteCaliperTest.Examples
import CaliperExamples.ROReuse

/-!
# A stated claim for an oracle program

The random-oracle game of `CaliperExamples/ROReuse.lean` (two uniform draws from the tape,
the library swap, one hash of `r3` into `r4`), over the oracles `TapeOp ⊕ ROIdx`, claimed
concretely at width 64. The verifier's specification `gameRuntime` fixes the interface
`gameSpec`, the implementation `uniformImpl.sum (lazyRO 1)` (a uniform tape and a lazily sampled
random oracle), the unit cost model, and, for each initial table `T₀`, the precondition (the
RO table extends `T₀`) and the postcondition of `game_spec`, which read the hidden RO table. It
selects the expected time `gameTime .unit` (seven steps) and no buffer growth. `game_spec` is
one `ProbTriple`, so it gives both halves (`Spec.Holds.of_probTriple`).

Oracles are written with `Encodable`: `ROIdx` gets the instance below (`hash` is `0`, `program`
is `1`), `TapeOp` has code `0`, and a sum puts `inl a` at `2 * a` and `inr b` at `2 * b + 1`.
So the tape draws are calls to oracle `0` and the hash is a call to oracle `1`.
-/

open scoped ENNReal

namespace ConcreteCaliperTest.Oracle

open Caliper CaliperExamples.ROReuse Concrete

/-- The random-oracle interface's oracles are codes `0` (`hash`) and `1` (`program`). -/
instance : Encodable ROIdx where
  encode | .hash => 0 | .program => 1
  decode | 0 => some .hash | 1 => some .program | _ => none
  encodek := fun | .hash => rfl | .program => rfl

/-- The game at width 64. -/
abbrev gameProg : Stmt G 64 := game

/-- The verifier's specification: from any RO table extending `T₀`, the game leaves
`r3 = r0 ^^^ r1`, the table maps `[r3]` to `r4` and still extends `T₀`, in expected time
`gameTime .unit`, with no buffer growth. -/
noncomputable def gameRuntime : Spec G 64 where
  S := gameSpec
  C := .unit
  σ := Unit × Table 64
  I := uniformImpl.sum (lazyRO 1)
  Input := Table 64
  Pre T₀ _ st := Table.Extends T₀ st.2
  Post T₀ s st := s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
    st.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.2
  time := some fun _ => (gameTime .unit : ℝ≥0∞)
  space := some fun _ => (0, 0)

/-- The game meets `gameRuntime`, from the one triple `game_spec`. -/
theorem gameHolds : gameRuntime.Holds gameProg :=
  Spec.Holds.of_probTriple (T := fun _ => (gameTime .unit : ℝ≥0∞)) (B := fun _ => (0, 0))
    rfl rfl fun T₀ => game_spec .unit T₀

/-- info: `ConcreteCaliperTest.Oracle.gameProg` is written out as `ConcreteCaliperTest.Oracle.gameProg.witness`, digest 0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7 -/
#guard_msgs in
concrete_program gameProg

/-- The claim, as a predicate on the digest: the game meets `gameRuntime`, and its tree has
digest `D`. -/
def GameClaim (D : ℕ) : Prop := gameRuntime.Holds gameProg ∧ ConcreteTree gameProg.tree D

theorem gameClaim :
    GameClaim 0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7 :=
  ⟨gameHolds, by rw [gameProg.witness_eq]; concrete_tree⟩

/-- info: accepted: `ConcreteCaliperTest.Oracle.gameClaim` commits to 0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7; the tree is
  gameProg.tree -/
#guard_msgs in
#check_claim gameClaim : GameClaim

-- Oracles are encoded: the commitment is to this program's tree, and the same code with its oracles
-- swapped has another digest.
#guard gameProg.tree.digest? = some
  0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7
#guard (game.mapO (Sum.swap : G → ROIdx ⊕ TapeOp) : Stmt _ 64).tree.digest? = some
  0x1915312321bedd12258e70d91b5a40962b5166ce4376f4d21ad7e58c26517b4e

/-- A consumer of the claim gets the game's digest and one `ProbTriple`, against the specified
implementation, for every initial table. -/
example {D : ℕ} (h : GameClaim D) : ConcreteTree gameProg.tree D ∧ ∀ T₀,
    ProbTriple gameSpec (uniformImpl.sum (lazyRO 1)) .unit (gameRuntime.Pre T₀) gameProg
      (gameRuntime.Post T₀) (gameTime .unit : ℝ≥0∞) 0 0 :=
  ⟨h.2, h.1.probTriple (T := fun _ => (gameTime .unit : ℝ≥0∞)) (B := fun _ => (0, 0))
    rfl rfl⟩

/-! ## Named oracle programs

A named program of the same oracle type is a reference in a later program's tree. One of another
oracle type (the tape subroutine, renamed into the game world with `mapO`) is not a hole: it is
evaluated and written out in place, which is correct but costs its size. -/

/-- The tape subroutine at width 64, named on its own. -/
abbrev sample : Stmt TapeOp 64 := sample2

/-- info: `ConcreteCaliperTest.Oracle.sample` is written out as `ConcreteCaliperTest.Oracle.sample.witness`, digest 0xe6e96daf6ed5ae9a29c9e1cbdb797ef7370dca79ea3e07dd8570860d11bdd5b0 -/
#guard_msgs in
concrete_program sample

/-- Two games around a renamed tape subroutine. -/
def twoGames : Stmt G 64 := gameProg ;; sample.mapO Sum.inl ;; gameProg

/-- info: `ConcreteCaliperTest.Oracle.twoGames` is written out as `ConcreteCaliperTest.Oracle.twoGames.witness`, digest 0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690 -/
#guard_msgs in
concrete_program twoGames

-- `gameProg` is a reference in the tree of `twoGames`; `sample` is written out in place.
run_meta do
  let cs := (← Lean.getConstInfo ``twoGames.witness).value!.getUsedConstants
  unless cs.contains ``gameProg.witness && !cs.contains ``sample.witness do
    throwError "unexpected references: {cs}"

/-- Claims only that a game-world program is written out. -/
def AnyGame : ℕ → Prop := ConcreteProgram (ι := G) (w := 64) fun _ => True

theorem twoGamesClaim :
    AnyGame 0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690 :=
  ⟨twoGames.witness, ⟨twoGames, twoGames.witness_eq, trivial⟩, by concrete_tree⟩

/-- info: accepted: `ConcreteCaliperTest.Oracle.twoGamesClaim` commits to 0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690 -/
#guard_msgs (substring := true) in
#check_claim twoGamesClaim : AnyGame

-- Read back, the named game decoded once; the digest is that of the tree written out in full.
run_elab Sum.readsBack ``twoGamesClaim ``AnyGame (← `(twoGames))
#guard twoGames.tree.digest? = some
  0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690

-- The readback test fails on another program.
/-- error: decodes to another program -/
#guard_msgs in
run_elab Sum.readsBack ``twoGamesClaim ``AnyGame (← `((gameProg ;; gameProg)))

/-- The two games with each hash replaced by a call to `program`. -/
def twoGamesProgram : Stmt G 64 :=
  twoGames.mapO (Sum.map id fun | .hash => .program | .program => .hash)

-- Reading back uses the claim's oracle encoding: under a local instance that numbers the oracles
-- the other way, the tree still decodes to `twoGames`, and not to `twoGamesProgram`.
section
local instance (priority := high) swapped : Encodable ROIdx where
  encode | .hash => 1 | .program => 0
  decode | 1 => some .hash | 0 => some .program | _ => none
  encodek := fun | .hash => rfl | .program => rfl

run_elab Sum.readsBack ``twoGamesClaim ``AnyGame (← `(twoGames))

/-- error: decodes to another program -/
#guard_msgs in
run_elab Sum.readsBack ``twoGamesClaim ``AnyGame (← `(twoGamesProgram))

-- `gameProg` was named under the default instance, so here it is written out in place, not
-- referenced (the kernel checks `gameTwice.witness_eq` at this instance).
def gameTwice : Stmt G 64 := gameProg ;; gameProg

/-- info: `ConcreteCaliperTest.Oracle.gameTwice` is written out as `ConcreteCaliperTest.Oracle.gameTwice.witness`, digest 0xa765dd0e70cef17d10de5fab7a46244c4c184bfe0af37aaa7dccc9b3cd3df638 -/
#guard_msgs in
concrete_program gameTwice

run_elab do
  let cs := (← Lean.getConstInfo ``gameTwice.witness).value!.getUsedConstants
  if cs.contains ``gameProg.witness then throwError "`gameProg` is referenced"
end

end ConcreteCaliperTest.Oracle
