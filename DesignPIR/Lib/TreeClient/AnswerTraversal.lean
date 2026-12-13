import DesignPIR.Lib.TreeClient.AnswerData
import DesignPIR.Lib.TreeBuild.ClientContractNode

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild

/-- Read the answers in leaf order and contract each internal node after both children. -/
def traverseAnswersCode : ServerTree → ℕ → ℕ → Code Basis.standard 36
  | .nil, level, offset => unpackAnswerLeafCode level offset
  | .node _ left right, level, offset =>
    .seq (traverseAnswersCode left (level + 1) (offset + 1)) <|
      .seq (traverseAnswersCode right (level + 1) (offset + 1 + descriptorCount left))
        (contractNodeCode offset level (offset + 1) (offset + 1 + descriptorCount left))

def traverseAnswersSpace (J jStar : ℕ) : ServerTree → ℕ → ℕ
  | .nil, level => outputCount J jStar level
  | .node _ left right, level =>
    traverseAnswersSpace J jStar left (level + 1) + traverseAnswersSpace J jStar right (level + 1) +
      contractNodeSpace J jStar level

def traverseAnswersTime (J jStar : ℕ) : ServerTree → ℕ → ℕ
  | .nil, level => 13 * outputCount J jStar level + 22
  | .node _ left right, level =>
    traverseAnswersTime J jStar left (level + 1) + traverseAnswersTime J jStar right (level + 1) +
      contractNodeTime J jStar level

set_option maxHeartbeats 2000000 in
/-- Consume the subtree's separately packed answers and produce its contracted output. The
program writes only fresh scratch memory and the subtree's answer-pointer entries. -/
theorem traverseAnswersCode_execWithin {W J jStar level offset floor : ℕ} (T : ServerTree)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (answers : Fin T.numLeaves → List F2) (x : Data 36) (hW : 0 < W)
    (hTable : x.regs 26 + 7 * (level + T.height) ≤ x.regs 27)
    (hTargetDesc : x.regs 27 + (offset + descriptorCount T) ≤ x.regs 31)
    (hAnswerDesc : x.regs 31 + (offset + descriptorCount T) ≤ floor)
    (hFloor : floor ≤ x.regs 29)
    (hLevels : ClientLevelsAt J jStar level (level + T.height) (x.regs 26) x.mem)
    (hLeaf : LeafAnswerLengthsAt J jStar T level (x.regs 26) (x.regs 27) x.mem)
    (hTargets : TargetSubtreeAt J jStar T level (x.regs 27 + offset) floor (x.regs 29) x.mem target seed)
    (hSized : AnswerListsSized J jStar T level answers)
    (hInputEnd : x.regs 30 + (packedAnswerLists W answers).length ≤ x.regs 26)
    (hInput : Block.HoldsList (x.regs 30) (packedAnswerLists W answers) x.mem)
    (hFit : Fits W (x.regs 29 + traverseAnswersSpace J jStar T level)) :
    ∃ y, ExecWithin W (traverseAnswersCode T level offset) x y (traverseAnswersTime J jStar T level) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 31 = x.regs 31 ∧
      y.regs 29 = x.regs 29 + traverseAnswersSpace J jStar T level ∧
      y.regs 30 = x.regs 30 + (packedAnswerLists W answers).length ∧
      TargetAt (x.regs 31 + offset) floor (y.regs 29) y.mem (subtreeAnswer J jStar T level target seed answers) ∧
      ∀ a < x.regs 29, a < x.regs 31 + offset ∨ x.regs 31 + (offset + descriptorCount T) ≤ a →
        y.mem a = x.mem a := by
  induction T generalizing level offset x with
  | nil =>
    have hLength : (answers (0 : Fin 1)).length = outputCount J jStar level := by
      simpa only [ServerTree.leafDepth, Nat.add_zero] using hSized (0 : Fin 1)
    have hWords := packedAnswerLists_leaf (W := W) answers hLength
    erw [hWords] at hInputEnd hInput ⊢
    simp only [descriptorCount] at hAnswerDesc hTargetDesc ⊢
    obtain ⟨y, hy, hy26, hy27, hy31, hy29, hy30, hyPtr, hyBits, hyMem⟩ :=
      unpackAnswerLeafCode_execWithin (level := level) (offset := offset)
        (answerBits (outputCount J jStar level) (answers (0 : Fin 1))) x hW
        (by have := hLeaf.1; omega) (by omega) (by omega) hLeaf.2 hInput hFit
    exact ⟨y, hy, hy26, hy27, hy31, hy29, hy30, ⟨x.regs 29, hyPtr, hFloor, hy29.ge, hyBits⟩,
      fun a ha hSide => hyMem a ha (by omega)⟩
  | node label left right ihL ihR =>
    cases label
    let DL := offset + 1
    let DR := DL + descriptorCount left
    let FL := traverseAnswersSpace J jStar left (level + 1)
    let FR := traverseAnswersSpace J jStar right (level + 1)
    let FN := contractNodeSpace J jStar level
    let split := splitTargetSeed left right seed
    let aL (b : Fin left.numLeaves) := answers (Fin.castAdd right.numLeaves b)
    let aR (b : Fin right.numLeaves) := answers (Fin.natAdd left.numLeaves b)
    let A := subtreeAnswer J jStar left (level + 1) split.1 split.2.1 aL
    let B := subtreeAnswer J jStar right (level + 1) (rightTarget target split.1) split.2.2 aR
    let L := packedAnswerLists W aL
    let R := packedAnswerLists W aR
    have hWds : packedAnswerLists W answers = L ++ R := packedAnswerLists_node answers
    rw [hWds, List.length_append] at hInputEnd
    rw [hWds, Block.holdsList_append_iff] at hInput
    have hDescT : x.regs 27 + (DR + descriptorCount right) ≤ x.regs 31 := by
      simpa only [DL, DR, descriptorCount, Nat.add_assoc] using hTargetDesc
    have hDescA : x.regs 31 + (DR + descriptorCount right) ≤ floor := by
      simpa only [DL, DR, descriptorCount, Nat.add_assoc] using hAnswerDesc
    have hDL : offset < DL := by omega
    have hDR : DL < DR := by have := descriptorCount_pos left; omega
    have hCountR := descriptorCount_pos right
    change Fits W (x.regs 29 + (FL + FR + FN)) at hFit
    have hl := le_max_left left.height right.height
    have hr := le_max_right left.height right.height
    simp only [BinaryTree.height] at hTable hLevels
    rw [TargetSubtreeAt] at hTargets
    obtain ⟨u, hu, hu26, hu27, hu31, hu29, hu30, huAnswer, huMem⟩ :=
      ihL (level := level + 1) (offset := DL) split.1 split.2.1 aL x (by omega)
        (by omega) (by omega) hFloor
        (hLevels.of_frame (by omega) (by omega) (fun _ _ => rfl)) hLeaf.1
        (by simpa only [DL, Nat.add_assoc] using hTargets.2.1) hSized.left
        (by change x.regs 30 + L.length ≤ x.regs 26; omega) hInput.1
        (by change Fits W (x.regs 29 + FL); exact hFit.of_le (by omega))
    change u.regs 29 = x.regs 29 + FL at hu29
    change u.regs 30 = x.regs 30 + L.length at hu30
    change TargetAt (x.regs 31 + DL) floor (u.regs 29) u.mem A at huAnswer
    have huLow (a : ℕ) (ha : a < x.regs 31) : u.mem a = x.mem a :=
      huMem a (by omega) (Or.inl (by omega))
    have huData (a : ℕ) (ha : floor ≤ a) (hb : a < x.regs 29) : u.mem a = x.mem a :=
      huMem a hb (Or.inr (by omega))
    have huLevels : ClientLevelsAt J jStar (level + 1) (level + 1 + right.height) (u.regs 26) u.mem := by
      rw [hu26]
      exact hLevels.of_frame (by omega) (by omega) (fun a ha => huLow a (by omega))
    have huLeaf : LeafAnswerLengthsAt J jStar right (level + 1) (u.regs 26) (u.regs 27) u.mem := by
      rw [hu26, hu27]
      exact hLeaf.2.of_frame (fun a ha => huLow a (by omega))
    have huTargets : TargetSubtreeAt J jStar right (level + 1) (u.regs 27 + DR) floor
        (u.regs 29) u.mem (rightTarget target split.1) split.2.2 := by
      rw [hu27]
      have hRight : TargetSubtreeAt J jStar right (level + 1) (x.regs 27 + DR) floor
          (x.regs 29) x.mem (rightTarget target split.1) split.2.2 := by
        simpa only [DR, DL, Nat.add_assoc] using hTargets.2.2
      exact hRight.mono (by omega) (fun a _ ha => huLow a (by omega)) huData
    have huInputEnd : u.regs 30 + R.length ≤ u.regs 26 := by omega
    have huInput : Block.HoldsList (u.regs 30) R u.mem := by
      rw [hu30]
      exact hInput.2.frame (fun a _ ha => huLow a (by omega))
    obtain ⟨v, hv, hv26, hv27, hv31, hv29, hv30, hvAnswer, hvMem⟩ :=
      ihR (level := level + 1) (offset := DR) (rightTarget target split.1) split.2.2 aR u
        (by omega) (by rwa [hu27, hu31]) (by rwa [hu31]) (by omega) huLevels huLeaf huTargets
        hSized.right huInputEnd huInput
        (by change Fits W (u.regs 29 + FR); exact hFit.of_le (by omega))
    change v.regs 29 = u.regs 29 + FR at hv29
    change v.regs 30 = u.regs 30 + R.length at hv30
    change TargetAt (u.regs 31 + DR) floor (v.regs 29) v.mem B at hvAnswer
    have hvLow (a : ℕ) (ha : a < x.regs 31) : v.mem a = x.mem a :=
      (hvMem a (by omega) (Or.inl (by omega))).trans (huLow a ha)
    have hvData (a : ℕ) (ha : floor ≤ a) (hb : a < x.regs 29) : v.mem a = x.mem a :=
      (hvMem a (by omega) (Or.inr (by omega))).trans (huData a ha hb)
    have hArgs : ClientLevelsAt J jStar level (level + (BinaryTree.node () left right).height)
        (v.regs 26) v.mem := by
      rw [hv26, hu26, BinaryTree.height]
      exact hLevels.of_frame le_rfl le_rfl (fun a ha => hvLow a (by omega))
    have hRow : level < level + (BinaryTree.node () left right).height := by simp
    have hN := hArgs level le_rfl hRow 0
    have hR := hArgs level le_rfl hRow 1
    have hA := hArgs level le_rfl hRow 3
    change v.mem (v.regs 26 + 7 * level + 0) = targetLength J jStar level at hN
    change v.mem (v.regs 26 + 7 * level + 1) = outputCount J jStar level at hR
    change v.mem (v.regs 26 + 7 * level + 3) = answerWeightCount J jStar level at hA
    have hParent : TargetAt (v.regs 27 + offset) floor (v.regs 29) v.mem target := by
      rw [hv27, hu27]
      exact hTargets.1.mono (by omega) (hvLow _ (by omega)) hvData
    have hLeft : TargetAt (v.regs 31 + DL) floor (v.regs 29) v.mem A := by
      rw [hv31, hu31]
      exact huAnswer.mono (by omega) (hvMem _ (by omega) (Or.inl (by omega)))
        (fun a ha hb => hvMem a hb (Or.inr (by omega)))
    obtain ⟨targetBase, hTargetPtr, _, hTargetSep, hTargetBits⟩ := hParent
    obtain ⟨leftBase, hLeftPtr, _, hLeftSep, hLeftBits⟩ := hLeft
    obtain ⟨rightBase, hRightPtr, _, hRightSep, hRightBits⟩ := hvAnswer
    obtain ⟨y, hy, hy29, hyPtr, hyBits, hyMem, hyFrame⟩ :=
      contractNodeCode_execWithin (level := level) (offset := offset) (leftOffset := DL)
        (rightOffset := DR) target A B v hW (by omega) (by omega) (by omega) (by omega) (by omega)
        hTargetPtr hLeftPtr (by rwa [hv31]) (by simpa only [Nat.add_zero] using hN)
        (by simpa only [Nat.add_assoc] using hA) (by simpa only [Nat.add_assoc] using hR)
        hTargetSep hLeftSep hRightSep (by change Fits W (v.regs 29 + FN); exact hFit.of_le (by omega))
        hTargetBits hLeftBits hRightBits
    change y.regs 29 = v.regs 29 + FN at hy29
    have hy26 := (hyFrame 26 (by decide) (by decide)).trans (hv26.trans hu26)
    have hy27 := (hyFrame 27 (by decide) (by decide)).trans (hv27.trans hu27)
    have hy31 := (hyFrame 31 (by decide) (by decide)).trans (hv31.trans hu31)
    refine ⟨y, (hu.seq (hv.seq hy)).mono (by simp only [traverseAnswersTime]; omega),
      hy26, hy27, hy31, ?_, ?_, ?_, ?_⟩
    · change y.regs 29 = x.regs 29 + (FL + FR + FN)
      omega
    · rw [hyFrame 30 (by decide) (by decide), hv30, hu30, hWds, List.length_append, Nat.add_assoc]
    · let base := v.regs 29 + (2 * answerWeightCount J jStar level + 2)
      refine ⟨base, ?_, by omega, ?_, hyBits⟩
      · rwa [← hu31, ← hv31]
      · simp only [hy29, base, FN, contractNodeSpace, Nat.add_assoc, Nat.le_refl]
    · intro a ha hSide
      have hSide' : a < x.regs 31 + offset ∨ x.regs 31 + (DR + descriptorCount right) ≤ a := by
        simpa only [DL, DR, descriptorCount, Nat.add_assoc] using hSide
      have hU := huMem a ha (hSide'.imp (by omega) (by omega))
      have hV := hvMem a (by omega) (hSide'.imp (by omega) (by omega))
      have hY := hyMem a (by omega) (by omega)
      exact hY.trans (hV.trans hU)

end DesignPIR.Lib.TreeClient
