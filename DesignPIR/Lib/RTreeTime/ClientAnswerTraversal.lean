import DesignPIR.Lib.RTreeTime.ClientAddressFlow
import DesignPIR.Lib.RTreeTime.ClientQueryPacking
import DesignPIR.Lib.TreeClient.AnswerTraversal

/-! Decode and contract every packed answer within the tree client workspace. -/

open private loadAnswerLeaf loadAnswerLeaf_execWithin finishAnswerLeaf recordLeafAnswer
  finishAnswerLeaf_execWithin unpackLeafBank unpackLeafBank_injective from DesignPIR.Lib.TreeClient.AnswerLeaf

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeClient

private theorem load_answer_leaf_bound {W L k level : ℕ} {x y : Data 36}
    (h : Exec W (loadAnswerLeaf level) x y k) (hAddr : x.regs 26 + leafAnswerField level < L) :
    ExecBoundedExact W L (loadAnswerLeaf level) x y k := by
  unfold loadAnswerLeaf at h ⊢
  cases h with
  | seq hLoad hTail =>
    exact .seq (client_read_level_bound hLoad hAddr) (.of_exec_regOnly (by decide) hTail)

private theorem finish_answer_leaf_bound {W L k offset : ℕ} {x y : Data 36}
    (h : Exec W (finishAnswerLeaf offset) x y k) (hAddr : x.regs 31 + offset < L) :
    ExecBoundedExact W L (finishAnswerLeaf offset) x y k := by
  unfold finishAnswerLeaf at h ⊢
  cases h with
  | seq hCount hTail =>
    refine .seq (.of_exec_regOnly (by decide) hCount) ?_
    have hAddr' := hAddr
    rw [← hCount.regs_eq (by decide)] at hAddr'
    apply client_indexed_access_bound (by decide) hTail hAddr'
    intro a b m he hAddr
    cases he with
    | seq he hRest =>
      cases he with
      | op he =>
        exact .seq (.op hAddr he) (.of_exec_regOnly (by decide) hRest)

/-- Leaf unpacking decodes the precise packed block and preserves every earlier cell except
the leaf's answer descriptor. -/
theorem unpack_answer_leaf_execBounded {W L N level offset : ℕ} (answer : Bits N) (x : Data 36)
    (hW : 0 < W) (hMeta : x.regs 26 + leafAnswerField level < x.regs 29)
    (hDesc : x.regs 31 + offset < x.regs 29)
    (hPackedEnd : x.regs 30 + (pack W answer).length ≤ x.regs 29)
    (hLen : x.mem (x.regs 26 + leafAnswerField level) = N)
    (hPacked : Block.HoldsList (x.regs 30) (pack W answer) x.mem)
    (hFit : Fits W (x.regs 29 + N)) (hBelow : x.regs 29 + N ≤ L) :
    ∃ y, ExecBounded W L (unpackAnswerLeafCode level offset) x y (13 * N + 22) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 31 = x.regs 31 ∧
      y.regs 29 = x.regs 29 + N ∧ y.regs 30 = x.regs 30 + (pack W answer).length ∧
      y.mem (x.regs 31 + offset) = x.regs 29 ∧ BitsAt (x.regs 29) y.mem answer ∧
      ∀ a < x.regs 29, a ≠ x.regs 31 + offset → y.mem a = x.mem a := by
  have hPackLen : (pack W answer).length = packedWordCount W N := length_pack hW _
  obtain ⟨u, hu, hu0, hu1, hu2, huMem, huFrame⟩ := loadAnswerLeaf_execWithin
    (level := level) (hFit.of_le (by omega)) hLen (hFit.of_le (by omega))
  have huBound : ExecBounded W L (loadAnswerLeaf level) x u 5 := by
    obtain ⟨m, hm, he⟩ := hu
    exact ⟨m, hm, load_answer_leaf_bound he (by omega)⟩
  obtain ⟨v, hv, hvP, hvFrame⟩ := TreeMain.execBounded_rename_post unpackLeafBank_injective (x := u)
    (Q := fun v => v.regs 2 = N ∧ BitsAt (x.regs 29) v.mem answer ∧
      ∀ a < x.regs 29, v.mem a = x.mem a) (by
      obtain ⟨v, hv, _, _, hv2, hvBits, hvFrame⟩ := unpack_execBounded answer
        (u.comap unpackLeafBank) hW hu2
        (by change Fits W (u.regs 1 + N); rwa [hu1])
        (by change u.regs 1 + N ≤ L; rwa [hu1])
        (by change u.regs 0 + (pack W answer).length ≤ u.regs 1; rwa [hu0, hu1])
        (by change Block.HoldsList (u.regs 0) (pack W answer) u.mem; rwa [hu0, huMem])
      exact ⟨v, hv, hv2, hu1 ▸ hvBits, fun a ha =>
        (hvFrame a (Or.inl (by change a < u.regs 1; rwa [hu1]))).trans (congrFun huMem a)⟩)
  obtain ⟨hv2, hvBits, hvMem⟩ := hvP
  change v.regs 2 = N at hv2
  have hvHigh (i : Fin 36) (hi : 26 ≤ i.val) : v.regs i = x.regs i :=
    (hvFrame i (by
      intro j he
      have h := congrArg Fin.val he
      change j.val = i.val at h
      have := j.isLt
      omega)).trans (huFrame i hi)
  have hv31 := hvHigh 31 (by decide)
  have hv29 := hvHigh 29 (by decide)
  have hv30 := hvHigh 30 (by decide)
  obtain ⟨y, hy, hy26, hy27, hy31, hy29, hy30, hyMem⟩ := finishAnswerLeaf_execWithin
    (offset := offset) hW (by rw [hv31]; exact hFit.of_le (by omega))
    (by rwa [hv29, hv2]) (by rw [hv30, hv2, ← hPackLen]; exact hFit.of_le (by omega))
  have hyBound : ExecBounded W L (finishAnswerLeaf offset) v y 13 := by
    obtain ⟨m, hm, he⟩ := hy
    exact ⟨m, hm, finish_answer_leaf_bound he (by rw [hv31]; omega)⟩
  rw [hv31, hv29] at hyMem
  exact ⟨y, (huBound.seq (hv.seq hyBound)).mono (by omega),
    hy26.trans (hvHigh 26 (by decide)), hy27.trans (hvHigh 27 (by decide)), hy31.trans hv31,
    by simpa only [hv29, hv2] using hy29, by simpa only [hv30, hv2, ← hPackLen] using hy30,
    by simp only [hyMem, Function.update_self], fun i => by
      rw [hyMem, Function.update_of_ne (by omega)]
      exact hvBits i,
    fun a ha hout => by rw [hyMem, Function.update_of_ne hout]; exact hvMem a ha⟩

set_option maxHeartbeats 2000000 in
/-- Consume the subtree's separately packed answers and produce its contracted output. The
program writes only fresh scratch memory and the subtree's answer-pointer entries. -/
theorem traverse_answers_execBounded {W Bnd J jStar level offset floor : ℕ} (T : ServerTree)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (answers : Fin T.numLeaves → List F2) (x : Data 36) (hW : 0 < W)
    (hBnd : 2 ≤ Bnd) (hWidth : Bnd ≤ 2 ^ W)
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
    (hSlack : 2 * (x.regs 29 + traverseAnswersSpace J jStar T level) ≤ Bnd) :
    ∃ y, ExecBounded W Bnd (traverseAnswersCode T level offset) x y (traverseAnswersTime J jStar T level) ∧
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
    change 2 * (x.regs 29 + outputCount J jStar level) ≤ Bnd at hSlack
    have hBelow : x.regs 29 + outputCount J jStar level ≤ Bnd := by omega
    have hFit : Fits W (x.regs 29 + outputCount J jStar level) := by
      unfold Fits
      omega
    obtain ⟨y, hy, hy26, hy27, hy31, hy29, hy30, hyPtr, hyBits, hyMem⟩ :=
      unpack_answer_leaf_execBounded (level := level) (offset := offset)
        (answerBits (outputCount J jStar level) (answers (0 : Fin 1))) x hW
        (by have := hLeaf.1; omega) (by omega) (by omega) hLeaf.2 hInput hFit hBelow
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
    change 2 * (x.regs 29 + (FL + FR + FN)) ≤ Bnd at hSlack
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
        (by change 2 * (x.regs 29 + FL) ≤ Bnd; omega)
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
        (by change 2 * (u.regs 29 + FR) ≤ Bnd; omega)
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
      contract_node_execBounded (level := level) (offset := offset) (leftOffset := DL)
        (rightOffset := DR) target A B v hBnd hWidth (by omega) (by omega) (by omega) (by omega) (by omega)
        hTargetPtr hLeftPtr (by rwa [hv31]) (by simpa only [Nat.add_zero] using hN)
        (by simpa only [Nat.add_assoc] using hA) (by simpa only [Nat.add_assoc] using hR)
        hTargetSep hLeftSep hRightSep (by change 2 * (v.regs 29 + FN) ≤ Bnd; omega)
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

end DesignPIR.Lib.RTreeTime
