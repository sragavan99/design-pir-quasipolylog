import DesignPIR.Defs.TimingSmallTree
import DesignPIR.Lib.TwoBuild.Ranking

/-! # Checks of the ordered running-time constructions -/

namespace DesignPIR.Sanity

open Finset DesignPIR.Lib

/-- The ceiling half is the left child, so the depths for three leaves are `2, 2, 1`. -/
example : timingBalancedTree 3 = .node () (.node () .nil .nil) .nil := by
  norm_num [timingBalancedTree]

example : ¬ timingBalancedTree 3 = .node () .nil (.node () .nil .nil) := by
  norm_num [timingBalancedTree]

example (b : Fin 3) : (timingLeafNumber (s := 3) (by norm_num [timingBalancedTree, BinaryTree.numLeaves]) b).val =
    b.val := rfl

/-- Size order precedes colex order, even when the singleton has the highest position. -/
example : timingSetBefore ({2} : Finset (Fin 3)) {0, 1} := by decide

example : timingSetBefore ({0, 2} : Finset (Fin 3)) {1, 2} := by decide

example : ¬ timingSetBefore ({1, 2} : Finset (Fin 3)) {0, 2} := by decide

example : timingRecord 3 6 = ![0, 1, 1] := by decide

example : timingFieldBits 4 6 = [false, true, true, false] := by decide

/-- The first path-code field begins at the low end of the path field. -/
example : Nat.ofDigits 2 ((timingFieldBits 2 1 ++ timingFieldBits 2 2).map Bool.toNat) = 9 := by decide

example : timingInitialNodes 1 1 = {0} := by
  classical
  have hZero (w : ℕ) : timingRecord w 0 = 0 := by
    funext i
    simp [timingRecord]
  have hCount : min 1 (2 ^ stageFieldDegree 1) = 1 := by decide
  rw [timingInitialNodes, hCount, Finset.range_one, Finset.image_singleton, hZero]
  exact congrArg (fun x : StageField 1 => ({x} : Finset (StageField 1)))
    (stageFieldBasis 1).equivFun.symm.map_zero

/-- A region follows the preceding component codes. Its first summary block
is the high digit, so the string with only that block set has offset two. -/
example : timingChildRegion 8 3 6 = 30 := by decide

example : timingTabulationIndex (d := 2) (μ := 1) 3 ![![1], ![0]] = 14 ∧
    timingTabulationIndex (d := 2) (μ := 1) 3 ![![0], ![1]] = 13 := by decide

private theorem orderedTableRank {Alphabet : Type} [Fintype Alphabet] {w : ℕ} {U : Finset (Finset (Fin w))}
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (c : TableCoordinate Alphabet U) :
    (TwoBuild.tableCoord U letter c).val = timingTableRank (Fintype.card Alphabet) (fun x => (letter x).val) c := by
  rw [TwoBuild.tableCoord_val_eq_sum, TwoBuild.wordCode_val]
  rfl

private def toyDenseAddress : Bits 1 × Fin 1 ≃ Fin 2 :=
  (Equiv.prodCongr TwoBuild.bitCode (Equiv.refl _)).trans finProdFinEquiv

private def toyDenseTable : DepirStoredServer (Bits 2) where
  storedLength := 2
  queryLength := 1
  answerLength := 1
  prep := id
  answer stored q a := stored (toyDenseAddress (q, a))

/-- The dense layout puts the answer to the one query bit at its numerical index. -/
example : toyDenseTable.StoresAllAnswers toyDenseTable.answer := by
  refine ⟨rfl, toyDenseAddress, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro q a
  change a.val + 1 * (TwoBuild.bitCode q).val = timingBitValue q * 1 + a.val
  rw [TwoBuild.bitCode_val, timingBitValue, Nat.one_mul, Nat.mul_one, Nat.add_comm]

/-- Replacing the prescribed first stored bit with zero violates the dense table
clause at a database where that bit is one. -/
example : ¬ toyDenseTable.StoresAllAnswers (fun _ _ _ => 0) := by
  rintro ⟨_, address, _, hPrep, _⟩
  have h := hPrep (fun _ => 1) (fun _ => 0) ⟨0, by change 0 < 1; decide⟩
  change (1 : F2) = 0 at h
  exact one_ne_zero h

private def padCommon {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) : CommonPreprocessedPIRScheme n s :=
  { P with
    dlen := P.dlen + 1
    prep := fun db => Fin.append (P.prep db) (fun _ => 0)
    answer := fun b db q => P.answer b (fun i => db (Fin.castAdd 1 i)) q }

/-- Even padding that preserves the composed PIR answers is excluded from the timed
layout. The least stage and the order-ranked message lengths fix the exact size. -/
example {n : ℕ} {ε : ℝ} (P : CommonPreprocessedPIRScheme n 2)
    (h : P.FollowsCanonicalTwo ε) : ¬ (padCommon P).FollowsCanonicalTwo ε := by
  rintro ⟨j', _, hLeast', _, _, hLayout'⟩
  obtain ⟨j, _, hLeast, _, _, hLayout⟩ := h
  have hj : j' = j := hLeast'.unique hLeast
  subst j'
  by_cases hSmall : firstTreeStage n ≤ j
  · rw [ite_eq_left hSmall] at hLayout hLayout'
    have hLen := (hLayout 0).1
    have hLen' := (hLayout' 0).1
    change P.dlen = 2 ^ P.qlen 0 * P.alen 0 at hLen
    change P.dlen + 1 = 2 ^ P.qlen 0 * P.alen 0 at hLen'
    omega
  · rw [ite_eq_right hSmall] at hLayout hLayout'
    have hLen := hLayout.1
    have hLen' := hLayout'.1
    change P.dlen + 1 = _ at hLen'
    omega

end DesignPIR.Sanity
