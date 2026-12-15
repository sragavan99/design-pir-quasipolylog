import DesignPIR.Lib.RTreeTime.DirectWidePreparation
import DesignPIR.Lib.TwoServers.SummaryBounds

/-! Word fit and summary slice room for every ancestor's direct entry and record lift. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeServers TwoServers

set_option autoImplicit false

/-- The generator and lift use the original query stage's dimensions.
Only the root record can require two physical words. -/
structure DirectSelectorAncestorFit (W J jStar d j stride : ℕ) : Prop where
  width_pos : 0 < W
  root_width : lagrangeWidth j ≤ 2 * W
  cutoff_width : lagrangeWidth jStar ≤ W
  child_width : lagrangeWidth (j - 1) ≤ W
  narrow_width : 0 < d → lagrangeWidth j < W
  stage_bits : j + 1 < W
  degree : stageFieldDegree j < W
  levels : EntryLevelsFit W j
  slot_room : twoSummarySlotWords j ≤ stride
  record_room : lagrangeWidth j ≤ stride
  alphabet_fit : Fits W (2 ^ (depirLevelBounds J jStar d).alphabetLog)
  dense_width : (depirLevelBounds J jStar d).alphabetLog * lagrangeWidth jStar ≤ W
  shared_radix : Fits W (componentSharedRadix J jStar d)

private theorem direct_selector_ancestor_width_mono : Monotone lagrangeWidth := by
  intro a b h
  unfold lagrangeWidth
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ h)) _

/-- Linear address admission fits every ancestor's record, geometry and evaluator
operands at the occupied leaf's actual machine width. -/
theorem DirectWideAdmission.selector_ancestor_fit {n t jStar W L T d j : ℕ} {b : Fin (t + 1)}
    (h : DirectWideAdmission n t jStar W L T b) (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (hAddress : n + L ≤ 2 ^ W)
    (hd : d ≤ serverLeafLevel t b) (hj : j = firstTreeStage n - d * jStar) (hCut : jStar < j) :
    DirectSelectorAncestorFit W (firstTreeStage n) jStar d j
      (n / answerScratchSliceCount (Nat.clog 2 (t + 1))) := by
  let J := firstTreeStage n
  let stride := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  obtain ⟨_, _, _, hChild, _, _, _⟩ :=
    direct_wide_prefix_admission hn ht hStar hTree hAddress h
  have hTop : j ≤ J := hj.le.trans (Nat.sub_le ..)
  have hJ : 1 ≤ j := hStar.trans hCut.le
  have hAtMostChild : j - 1 ≤ J - 1 := Nat.sub_le_sub_right hTop _
  have hCutWidth : lagrangeWidth jStar ≤ W :=
    (direct_selector_ancestor_width_mono (show jStar ≤ j - 1 by omega)).trans
      ((direct_selector_ancestor_width_mono hAtMostChild).trans hChild.le)
  have hDegree : stageFieldDegree j < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hTop)).trans_lt h.field
  have hSlot : twoSummarySlotWords j ≤ stride :=
    (canonical_selector_summary_slot_le hTop).trans h.room.summary
  have hSlotFit : Fits W (twoSummarySlotWords j) := h.scratch.of_le <|
    hSlot.trans ((Nat.div_le_self ..).trans (Nat.le_add_left ..))
  let m := alphabetBits jStar (serverLeafLevel t b)
  let C := lagrangeQueryCap jStar
  let width := lagrangeWidth jStar
  have hCard : 1 ≤ C := by unfold C lagrangeQueryCap; omega
  have hWidth : 1 ≤ width := by
    exact (by decide : 1 ≤ lagrangeWidth 0).trans (direct_selector_ancestor_width_mono (Nat.zero_le _))
  have hM : (depirLevelBounds J jStar d).alphabetLog ≤ m := by
    rw [alphabet_bits_eq]
    exact Nat.pow_le_pow_right hWidth hd
  have hDegreeCut : 0 < stageFieldDegree jStar := by unfold stageFieldDegree; omega
  have hLetters : 2 ^ m ≤ (2 ^ m) ^ C := by
    simpa only [pow_one] using Nat.pow_le_pow_right Nat.one_le_two_pow hCard
  have hPositions : width + 1 ≤ (width + 1) ^ C := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le width)) hCard
  have hSummary : m * (width + 1) ≤ W := by
    have hLeft := (Nat.lt_two_pow_self (n := m)).le.trans hLetters
    have hRight := hPositions.trans (Nat.le_mul_of_pos_left _ hDegreeCut)
    have hCount : m * (width + 1) ≤ summaryLength jStar (2 ^ m) := by
      unfold summaryLength
      exact Nat.mul_comm _ _ ▸ Nat.mul_le_mul hRight hLeft
    exact hCount.trans h.summaryWidth
  have hStrict : (depirLevelBounds J jStar d).alphabetLog < W := by
    have hL : 2 ^ m ≤ W := by
      have hBound : (2 ^ m) ^ C ≤ summaryLength jStar (2 ^ m) := by
        unfold summaryLength
        exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hDegreeCut (Nat.pow_pos (Nat.succ_pos width)))
      exact (hLetters.trans hBound).trans h.summaryWidth
    exact hM.trans_lt (Nat.lt_two_pow_self.trans_le hL)
  have hComponents : Monotone (componentBits J jStar) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [componentBits]
    exact Nat.le_add_right ..
  have hSharedRadix : Fits W (componentSharedRadix J jStar d) := by
    have hSharedPair : componentSharedRadix J jStar d ≤ componentPairRadix J jStar d := by
      unfold componentSharedRadix componentPairRadix pairBits
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    have hPair : componentPairRadix J jStar d ≤ 2 ^ componentBits J jStar (d + 1) := by
      rw [component_pow_succ]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    exact h.setup.components.of_le (hSharedPair.trans (hPair.trans
      (Nat.pow_le_pow_right two_pos (hComponents (Nat.succ_le_succ hd)))))
  refine ⟨h.setup.width_pos, (direct_selector_ancestor_width_mono hTop).trans
    (by simpa only [two_mul] using h.rootWidth), hCutWidth,
    (direct_selector_ancestor_width_mono hAtMostChild).trans hChild.le, ?_, ?_, hDegree,
    twoSummary_entry_levels_fit hJ hSlotFit hDegree, hSlot, ?_, Nat.pow_lt_pow_right Nat.one_lt_two hStrict,
    (Nat.mul_le_mul hM (Nat.le_succ width)).trans hSummary, hSharedRadix⟩
  · intro hPos
    have hParent : j ≤ J - 1 := by
      have hMul := Nat.mul_pos hPos (by omega : 0 < jStar)
      rw [hj]
      omega
    exact (direct_selector_ancestor_width_mono hParent).trans_lt hChild
  · unfold stageFieldDegree at hDegree
    omega
  · exact (direct_selector_ancestor_width_mono hTop).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans h.room.completion)

/-- Narrow lifted records supply all four fitted words required by physical completion. -/
theorem DirectSelectorAncestorFit.lift_words {n W J jStar d j stride : ℕ}
    (hb : DirectSelectorAncestorFit W J jStar d j stride) (hd : 0 < d)
    (v : TaskAt n J jStar d j) (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (σ : Fin (lagrangeWidth jStar) → v.Alphabet) :
    let shared := (((configuration tower trunc hStar).stage j hj).labels.path p.1).sharedPositions
    Fits W (recordPositionMask shared) ∧ Fits W (packedSharedCode v.letterCoord shared p.2).val ∧
      Fits W (recordCode v.letterCoord σ).val ∧ Fits W (2 ^ (depirLevelBounds J jStar d).alphabetLog) := by
  intro shared
  have hShared := canonicalComponentShared_bound v tower trunc hStar hj p.1
  dsimp only at hShared
  rw [← pow_mul] at hShared
  exact ⟨(word_of_bits_lt _).trans_le (Nat.pow_le_pow_right two_pos (hb.narrow_width hd).le),
    ((packedSharedCode v.letterCoord shared p.2).isLt.trans_le hShared).trans hb.shared_radix,
    (recordCode v.letterCoord σ).isLt.trans_le (Nat.pow_le_pow_right two_pos hb.dense_width),
    hb.alphabet_fit⟩

end DesignPIR.Lib.RTreeTime
