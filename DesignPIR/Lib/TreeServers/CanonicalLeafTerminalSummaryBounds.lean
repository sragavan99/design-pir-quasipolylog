import DesignPIR.Lib.TreeServers.CanonicalLeafPreparationBounds
import DesignPIR.Lib.TreeServers.LeafTerminalSummaryInit

/-! Common word, scratch and lookup bounds for the terminal summary array. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter Finset RamKit Summaries SummariesAlt Tables TreeBuild TwoServers

set_option autoImplicit false

/-- The fixed lookup word covers all cutoff-coordinate coefficient offsets. -/
noncomputable def leafTerminalSummaryLookupDepth (jStar level : ℕ) : ℕ :=
  Nat.log 2 (stageFieldDegree jStar * leafTerminalCoordinateCount jStar (alphabetBits jStar level)) + 1

/-- Numeric inputs to the summary initializer and interpreter at a single leaf. -/
structure CanonicalLeafTerminalSummaryBounds (mode : ServerSetupMode) (n t jStar W : ℕ)
    (b : Fin (t + 1)) : Prop where
  workspace :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let j := J - level * jStar
    let H := answerLeafScratchBase mode W n jStar level
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    (leafTerminalSummaryWorkspace H J jStar level span).Valid j jStar
      (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) (H + n)
  power : Fits W (2 ^ (firstTreeStage n + 1))
  square : Fits W (4 * (firstTreeStage n + 1) ^ 2 + 32)
  levels :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    EntryLevelsFit W (jStar + (j - jStar))
  width :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    lagrangeWidth (jStar + (j - jStar)) < W
  degree :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    stageFieldDegree (jStar + (j - jStar)) < W
  lookup_le : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤
    firstTreeStage n - serverLeafLevel t b * jStar - jStar
  lookup_fit : Fits W (2 ^ leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b))
  summary_width : summaryLength jStar (2 ^ alphabetBits jStar (serverLeafLevel t b)) ≤ W
  span_pos : 0 < n / answerScratchSliceCount (Nat.clog 2 (t + 1))

/-- The selector's scratch and word bounds supply every size-dependent input.
The fixed terminal lookup only needs its depth to fit below the current stage. -/
theorem canonical_leaf_terminal_summary_bounds_of_lookup
    {mode : ServerSetupMode} {n t jStar W : ℕ} {b : Fin (t + 1)}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hb : CanonicalLeafPreparationBounds mode n t jStar W b)
    (hLookup : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤
      firstTreeStage n - serverLeafLevel t b * jStar - jStar) :
    CanonicalLeafTerminalSummaryBounds mode n t jStar W b := by
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let j := J - level * jStar
  let H := answerLeafScratchBase mode W n jStar level
  let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  have hLookupPos : 0 < leafTerminalSummaryLookupDepth jStar level := Nat.succ_pos _
  have hDepth : 0 < j - jStar := hLookupPos.trans_le hLookup
  have hj : jStar ≤ j := by omega
  have hTop : j ≤ J := Nat.sub_le ..
  have hEq : jStar + (j - jStar) = j := Nat.add_sub_of_le hj
  have hJ := hStar.trans (hj.trans hTop)
  have hStage : (level + 1) * jStar ≤ J := by
    rw [Nat.succ_mul]
    change jStar ≤ J - level * jStar at hj
    omega
  have hSpan : 0 < span := Nat.div_pos hb.selector.room.count (by unfold answerScratchSliceCount; omega)
  have hSlot : twoSummarySlotWords j ≤ span :=
    (canonical_selector_summary_slot_le hTop).trans hb.selector.room.summary
  have hSlotFit : Fits W (twoSummarySlotWords J) :=
    hb.selector.scratch.of_le (hb.selector.room.summary.trans ((Nat.div_le_self ..).trans (Nat.le_add_left ..)))
  have hRootLevels := twoSummary_entry_levels_fit hJ hSlotFit hb.selector.field
  have hDegree : stageFieldDegree j < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hTop)).trans_lt hb.selector.field
  have hLevels := twoSummary_entry_levels_fit (hStar.trans hj)
    (hSlotFit.of_le (canonical_selector_summary_slot_le hTop)) hDegree
  have hPower : Fits W (2 ^ (J + 1)) :=
    hRootLevels.geometry.of_le (Nat.le_mul_of_pos_left _ (by decide))
  have hSquare : Fits W (4 * (J + 1) ^ 2 + 32) :=
    hRootLevels.scalar.of_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  have hWidth (k : ℕ) (hk : k ≤ J) : lagrangeWidth k ≤ lagrangeWidth J := by
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hk)) _
  have hPairRoom : 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ span := by
    have hCut := hWidth jStar (hj.trans hTop)
    have hPar := hWidth j hTop
    have hCompletion : 4 * lagrangeWidth J ≤ span := hb.selector.room.completion
    omega
  have hEnd : canonicalSelectorProviderBase H span + canonicalSelectorProviderSpan span level ≤ H + n := by
    have hSlice := canonical_selector_slice_window (base := H) (n := n)
      (Nat.succ_le_of_lt (server_leaf_level_lt_clog ht b)) 0
    simpa [canonicalSelectorSlice, answerProviderSlice, canonicalSelectorProviderBase,
      canonicalSelectorProviderSpan, Nat.add_mul, Nat.add_assoc, span, level] using hSlice
  have hWorkspace := leaf_terminal_summary_workspace_valid hStage
    (hb.selector.room.component level (server_leaf_level_lt_clog ht b).le H) hb.selector.room.moduli hEnd
    ((twoSummary_blocks_le_slot (hStar.trans hj)).trans hSlot) hPairRoom
    ((twoSummary_frames_le_slot (hStar.trans hj) hj).trans hSlot) (by
      change canonicalSelectorStackWords jStar (j - jStar) ≤ span
      rw [canonical_selector_stack_words_eq]
      exact (twoSummary_stack_le_slot (hStar.trans hj) hj).trans hSlot)
  have hSummaryWidth : summaryLength jStar (2 ^ alphabetBits jStar level) ≤ W := by
    have hProbe : directLeafProbeSetupWidth jStar level ≤ W :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos (Nat.log 2 n))).trans hb.probe_width
    apply Nat.le_trans _ hProbe
    unfold directLeafProbeSetupWidth terminalFactorWidth
    dsimp only
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans (le_max_right ..)))
  refine ⟨hWorkspace, hPower, hSquare, ?_, ?_, ?_, hLookup, ?_, hSummaryWidth, hSpan⟩
  · change EntryLevelsFit W (jStar + (j - jStar))
    rw [hEq]
    exact hLevels
  · change lagrangeWidth (jStar + (j - jStar)) < W
    rw [hEq]
    exact (hWidth j hTop).trans_lt hb.selector.initial_width
  · change stageFieldDegree (jStar + (j - jStar)) < W
    rw [hEq]
    exact hDegree
  · exact hPower.of_le <| Nat.pow_le_pow_right two_pos
      (hLookup.trans ((Nat.sub_le j jStar).trans (hTop.trans (Nat.le_succ _))))

/-- One threshold accommodates the fixed lookup at every leaf of the tree. -/
theorem eventually_canonical_leaf_terminal_summary_bounds {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop, ∀ mode W (b : Fin (t + 1)),
      CanonicalLeafPreparationBounds mode n t jStar W b →
      CanonicalLeafTerminalSummaryBounds mode n t jStar W b := by
  let maxDepth := Nat.clog 2 (t + 1)
  let lookupBudget := ∑ b : Fin (t + 1), leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b)
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually
    (eventually_ge_atTop (maxDepth * jStar + lookupBudget))] with n hJ
  intro mode W b hb
  apply canonical_leaf_terminal_summary_bounds_of_lookup ht hStar hb
  have hBudget : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤ lookupBudget :=
    single_le_sum (f := fun k : Fin (t + 1) => leafTerminalSummaryLookupDepth jStar (serverLeafLevel t k))
      (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hLevel : (serverLeafLevel t b + 1) * jStar ≤ maxDepth * jStar :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (server_leaf_level_lt_clog ht b))
  rw [Nat.succ_mul] at hLevel
  change maxDepth * jStar + lookupBudget ≤ firstTreeStage n at hJ
  omega

end DesignPIR.Lib.TreeServers
