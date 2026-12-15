import DesignPIR.Lib.RTreeTime.DirectSelectorAncestorFit
import DesignPIR.Lib.RTreeTime.DirectSelectorAncestryBounds
import DesignPIR.Lib.RTreeTime.DirectSelectorStagePrepare

/-! Admit every successor selector setup in the fixed TREE scratch slices. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTimingFacts Summaries SummariesAlt
  Tables TreeBuild TreeClient TreeServers TwoServers

set_option autoImplicit false

/-- The direct leaf's address and dimension bounds provide one full native
setup and its term arena at every earlier ancestor. -/
theorem DirectWideAdmission.full_stage_bounds {n t jStar W L T d : ℕ} {b : Fin (t + 1)}
    (h : DirectWideAdmission n t jStar W L T b) (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (hAddress : n + L ≤ 2 ^ W)
    (hd : d < serverLeafLevel t b) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase .direct W n jStar level
    let stride := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    DirectSelectorFullStageBounds W L J jStar (level + 1) d H stride ∧
      CanonicalSelectorTermRoom (targetLength J jStar (d + 1)) jStar stride := by
  intro J level H stride
  let depth := Nat.clog 2 (t + 1)
  let j := J - (d + 1) * jStar
  have hLevel : level < depth := server_leaf_level_lt_clog ht b
  have hSucc : d + 1 ≤ level := Nat.succ_le_of_lt hd
  have hHeight : level < (tree t).height := by
    have hLeaf := leaf_depth_le_height (tree t) (leaves t b)
    rw [tree_leafDepth ht b] at hLeaf
    exact hLeaf
  have hDepth : d + 2 ≤ depth := by omega
  have hStageStrong : (d + 2) * jStar < J :=
    (Nat.mul_le_mul_right jStar hDepth).trans_lt hTree
  have hStage : (d + 1) * jStar ≤ J :=
    (Nat.mul_le_mul_right _ (Nat.le_succ (d + 1))).trans hStageStrong.le
  have hj : jStar < j := by
    rw [show d + 2 = (d + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at hStageStrong
    change jStar < J - (d + 1) * jStar
    omega
  have hAncestor := h.selector_ancestor_fit hn ht hStar hTree hAddress hSucc (show j = J - (d + 1) * jStar from rfl) hj
  have hTerm := (h.room.child (d + 1) (Nat.succ_pos _) (hSucc.trans_lt hHeight)).1
  have hRoom := (h.selector_ancestry_bounds ht).descendant d hd
  have hQueryCap : queryCap J jStar (d + 1) =
      selectorDegree jStar (d + 1) * lagrangeQueryCap j := rfl
  have hProviderEnd :
      canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1) ≤ H + n := by
    have hEq : canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1) =
        canonicalSelectorSlice H stride (d + 2) 0 := by
      simp [canonicalSelectorProviderBase, canonicalSelectorProviderSpan, canonicalSelectorSlice,
        answerProviderSlice, Nat.add_mul, Nat.add_assoc]
    rw [hEq]
    exact canonical_selector_slice_window hDepth 0
  have hOuter : canonicalSelectorProviderBase H stride ≤ H + n :=
    (Nat.le_add_right ..).trans hProviderEnd
  have hPrefix : H + stride ≤ H + n :=
    (show H + stride ≤ canonicalSelectorProviderBase H stride by
      unfold canonicalSelectorProviderBase
      omega).trans hOuter
  obtain ⟨_, hJ, _, _, _, _, hWork⟩ := direct_wide_prefix_admission hn ht hStar hTree hAddress h
  change prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + stride at hWork
  have hRetained : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + n := hWork.trans hPrefix
  have hScalar : selectorScalarAddress H stride J jStar d 0 ≤ H + n := by
    have hScalarRoom : d * truncationBlocks J jStar ≤ stride :=
      (Nat.mul_le_mul_right _ ((Nat.le_of_lt hd).trans hLevel.le)).trans h.room.scalars
    apply le_trans _ hOuter
    unfold selectorScalarAddress canonicalSelectorProviderBase
    omega
  have hField : stageFieldDegree jStar < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans hStage))).trans_lt h.field
  have hModulus : Fits W (stageModulus jStar) :=
    (galois_modulus_lt (stageFieldDegree jStar)).trans_le (Nat.pow_le_pow_right two_pos hField)
  have hDepthFit : Fits W (j + (2 * jStar + 1)) := by
    apply (h.selector_ancestry_bounds ht).caps.of_le
    have hCut : jStar ≤ J := (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans hStage
    have hPre : j + jStar ≤ J := by
      have hMul : jStar ≤ (d + 1) * jStar := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
      change J - (d + 1) * jStar + jStar ≤ J
      omega
    have hSquare : 2 * J + 1 ≤ (J + 1) ^ 2 := by nlinarith
    exact (show j + (2 * jStar + 1) ≤ 2 * J + 1 by omega).trans hSquare
  have hRank : (canonicalSelectorTermWorkspace H stride (d + 1)).rankBase +
      selectorProductRankBound (targetLength J jStar (d + 1)) (2 ^ jStar) (2 ^ jStar) ≤ H + n :=
    (canonical_selector_slice_end_le (i := 9) (k := 10) (by decide) hTerm.rank).trans
      (canonical_selector_slice_window (hSucc.trans hLevel.le) 10)
  refine ⟨⟨⟨hStage, h.moduli, ?_, fun i hi => (h.setup.levels i (hi.trans hSucc)).caps,
    fun i hi => (h.setup.levels i (hi.trans hSucc)).query, hQueryCap.symm ▸ hRoom,
    h.scratch.of_le hProviderEnd, hProviderEnd.trans h.frontier⟩, by omega,
    fun _ => hJ, h.scratch.of_le hRetained, hRetained.trans h.frontier, h.scratch.of_le hScalar,
    h.setup.width_pos, hModulus, hField.trans Nat.lt_two_pow_self, hDepthFit, ?_, h.scratch.of_le hRank⟩, hTerm⟩
  · simpa only [alphabet_bits_eq] using hAncestor.alphabet_fit
  · rw [canonical_selector_stack_words_eq]
    have hTop : j + jStar ≤ J := by
      have hMul : jStar ≤ (d + 1) * jStar := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
      change J - (d + 1) * jStar + jStar ≤ J
      omega
    have hSpace := twoSummary_stack_le_slot (J := j + jStar) (jStar := jStar)
      (hStar.trans (Nat.le_add_left ..)) (Nat.le_add_left ..)
    rw [Nat.add_sub_cancel] at hSpace
    exact hSpace.trans ((canonical_selector_summary_slot_le hTop).trans h.room.summary)

end DesignPIR.Lib.RTreeTime
