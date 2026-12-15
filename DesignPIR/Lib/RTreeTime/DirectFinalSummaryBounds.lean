import DesignPIR.Lib.RTreeTime.DirectComponentGeometry
import DesignPIR.Lib.RTreeTime.DirectFinalGeneratorSetup
import DesignPIR.Lib.RTreeTime.DirectWideAdmission
import DesignPIR.Lib.TreeServers.CanonicalLeafTerminalSummaryBounds

/-! Admitted scratch slices for the direct TREE terminal summary. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter Finset RamKit RAddr RTwoTime
open Summaries SummariesAlt Tables TreeBuild TreeServers TwoServers

/-- The summary writer keeps the canonical slice addresses. Its generator
stores mixed-width descriptors in slice 10 and eight-word frames in slice 11. -/
def directFinalSummaryWorkspace (H J jStar level span : ℕ) : LeafTerminalSummaryWorkspace :=
  { leafTerminalSummaryWorkspace H J jStar level span with
    generator := directFinalGeneratorWorkspace H J jStar level span }

/-- The final-stage preorder includes a high-mask suffix on the split root. -/
def directFinalSummaryPreorderWords (J jStar level : ℕ) : ℕ :=
  let depth := J - level * jStar - jStar
  nodeWorkspaceWords jStar depth + if level = 0 then rootMaskSuffixSize jStar depth else 0

/-- The canonical final-summary workspace of an admitted direct server. -/
abbrev directLeafFinalSummaryWorkspace (n t jStar W : ℕ) (b : Fin (t + 1)) : LeafTerminalSummaryWorkspace :=
  directFinalSummaryWorkspace (answerLeafScratchBase .direct W n jStar (serverLeafLevel t b))
    (firstTreeStage n) jStar (serverLeafLevel t b) (n / answerScratchSliceCount (Nat.clog 2 (t + 1)))

/-- All addresses and operands at one final-summary call. -/
structure DirectFinalSummaryBounds (n t jStar W B : ℕ) (b : Fin (t + 1)) : Prop where
  workspace :
    let level := serverLeafLevel t b
    let j := firstTreeStage n - level * jStar
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    (directLeafFinalSummaryWorkspace n t jStar W b).Valid j jStar
      (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) B
  generator :
    let level := serverLeafLevel t b
    let j := firstTreeStage n - level * jStar
    let ws := directLeafFinalSummaryWorkspace n t jStar W b
    DirectGeneratorBounds W B j jStar (directFinalSummaryPreorderWords (firstTreeStage n) jStar level)
      ws.generator.streamWords (directTreeEntryWorkspace ws.preorder ws.moduli ws.generator)
  preorder_end :
    let level := serverLeafLevel t b
    let ws := directLeafFinalSummaryWorkspace n t jStar W b
    ws.preorder + directFinalSummaryPreorderWords (firstTreeStage n) jStar level ≤ ws.moduli
  stream_room :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    twoSummaryStreamWords j jStar ≤ (directLeafFinalSummaryWorkspace n t jStar W b).generator.streamWords
  scratch_fit : Fits W (directLeafFinalSummaryWorkspace n t jStar W b).scratchEnd
  stack_fit :
    let ws := directLeafFinalSummaryWorkspace n t jStar W b
    Fits W (ws.stack + ws.stackWords)
  summary_fit :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    Fits W ((directLeafFinalSummaryWorkspace n t jStar W b).summaries + truncationBlocks j jStar)
  record_fit :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    Fits W ((directLeafFinalSummaryWorkspace n t jStar W b).pairs + lagrangeWidth j)
  geometry_fit :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    Fits W ((directLeafFinalSummaryWorkspace n t jStar W b).geometry + truncationBlocks j jStar +
      truncationBlocks j jStar * lagrangeWidth jStar)
  stage : jStar < firstTreeStage n - serverLeafLevel t b * jStar
  stage_bits : firstTreeStage n - serverLeafLevel t b * jStar + 1 < W
  power : Fits W (2 ^ (firstTreeStage n + 1))
  square : Fits W (4 * (firstTreeStage n + 1) ^ 2 + 32)
  parent_width : lagrangeWidth (firstTreeStage n - serverLeafLevel t b * jStar) ≤ 2 * W
  descendant_width : 0 < serverLeafLevel t b → lagrangeWidth (firstTreeStage n - serverLeafLevel t b * jStar) < W
  cutoff_width : lagrangeWidth jStar ≤ W
  degree : stageFieldDegree (firstTreeStage n - serverLeafLevel t b * jStar) < W
  cutoff_degree : Fits W (stageFieldDegree jStar)
  alphabet_bits : alphabetBits jStar (serverLeafLevel t b) < W
  cutoff_payload : alphabetBits jStar (serverLeafLevel t b) * lagrangeWidth jStar ≤ W
  shared_radix : Fits W (componentSharedRadix (firstTreeStage n) jStar (serverLeafLevel t b))
  lookup_le : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤
    firstTreeStage n - serverLeafLevel t b * jStar - jStar
  lookup_fit : Fits W (2 ^ leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b))
  coordinates_fit : Fits W (leafTerminalCoordinateCount jStar (alphabetBits jStar (serverLeafLevel t b)))
  summary_width : summaryLength jStar (2 ^ alphabetBits jStar (serverLeafLevel t b)) ≤ W
  span_pos : 0 < n / answerScratchSliceCount (Nat.clog 2 (t + 1))

private theorem directFinalSummary_width_mono {j k : ℕ} (h : j ≤ k) : lagrangeWidth j ≤ lagrangeWidth k := by
  unfold lagrangeWidth
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ h)) _

private theorem directFinalSummary_alphabet_le {jStar m W : ℕ}
    (h : summaryLength jStar (2 ^ m) ≤ W) : m < W ∧ m * lagrangeWidth jStar ≤ W := by
  have hCap : 1 ≤ lagrangeQueryCap jStar := by unfold lagrangeQueryCap; omega
  have hDegree : 1 ≤ stageFieldDegree jStar := by unfold stageFieldDegree; omega
  have hWidth : 1 ≤ lagrangeWidth jStar + 1 := Nat.succ_pos _
  have hWidthPow : lagrangeWidth jStar + 1 ≤ (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar := by
    simpa only [pow_one] using Nat.pow_le_pow_right hWidth hCap
  have hAlphabet : 2 ^ m ≤ (2 ^ m) ^ lagrangeQueryCap jStar := by
    simpa only [pow_one] using Nat.pow_le_pow_right Nat.one_le_two_pow hCap
  have hWidthFactor : lagrangeWidth jStar + 1 ≤
      stageFieldDegree jStar * (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar :=
    hWidthPow.trans (Nat.le_mul_of_pos_left _ hDegree)
  constructor
  · exact (Nat.lt_two_pow_self (n := m)).trans_le (hAlphabet.trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < stageFieldDegree jStar *
        (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar)).trans h))
  · unfold summaryLength at h
    exact (Nat.mul_comm _ _ ▸ Nat.mul_le_mul
      ((Nat.le_succ _).trans hWidthFactor) ((Nat.lt_two_pow_self (n := m)).le.trans hAlphabet)).trans h

/-- The fixed coordinate offsets fit the lookup word. -/
theorem direct_final_summary_coordinate_offsets (jStar level : ℕ) :
    stageFieldDegree jStar * leafTerminalCoordinateCount jStar (alphabetBits jStar level) <
      2 ^ leafTerminalSummaryLookupDepth jStar level := by
  unfold leafTerminalSummaryLookupDepth
  exact Nat.lt_pow_succ_log_self (by decide) _

set_option maxHeartbeats 1000000 in
/-- Linear admission supplies the widened generator slices and every final-summary
operand once the fixed terminal lookup fits below the remaining stage depth. -/
theorem direct_final_summary_bounds_of_lookup {n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar) (hAdmission : DirectWideAdmission n t jStar W B T b)
    (hLookup : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤
      firstTreeStage n - serverLeafLevel t b * jStar - jStar) :
    DirectFinalSummaryBounds n t jStar W B b := by
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let j := J - level * jStar
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  let ws := directLeafFinalSummaryWorkspace n t jStar W b
  let oracleBase := canonicalSelectorProviderBase H span
  let oracleWords := canonicalSelectorProviderSpan span level
  have hLevel := server_leaf_level_lt_clog ht b
  have hLookupPos : 0 < leafTerminalSummaryLookupDepth jStar level := Nat.succ_pos _
  have hJStar : jStar < j := Nat.sub_pos_iff_lt.mp (hLookupPos.trans_le hLookup)
  have hj := hStar.trans hJStar.le
  have hTop : j ≤ J := Nat.sub_le ..
  have hJ := hj.trans hTop
  have hStage := hAdmission.setup.stage
  have hSpan : 0 < span := Nat.div_pos hAdmission.room.count (by unfold answerScratchSliceCount; omega)
  have hRootSlotFit : Fits W (twoSummarySlotWords J) := hAdmission.scratch.of_le <|
    hAdmission.room.summary.trans ((Nat.div_le_self ..).trans (Nat.le_add_left ..))
  have hSlot : twoSummarySlotWords j ≤ span :=
    (canonical_selector_summary_slot_le hTop).trans hAdmission.room.summary
  have hDegree : stageFieldDegree j < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hTop)).trans_lt hAdmission.field
  have hRootLevels := twoSummary_entry_levels_fit hJ hRootSlotFit hAdmission.field
  have hLevels := twoSummary_entry_levels_fit hj
    (hRootSlotFit.of_le (canonical_selector_summary_slot_le hTop)) hDegree
  have hPairRoom : 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ span := by
    have hCut := directFinalSummary_width_mono (hJStar.le.trans hTop)
    have hPar := directFinalSummary_width_mono hTop
    have hCompletion : 4 * lagrangeWidth J ≤ span := hAdmission.room.completion
    omega
  have hOracleEnd : oracleBase + oracleWords ≤ H + n := by
    have hSlice := canonical_selector_slice_window (base := H) (n := n)
      (Nat.succ_le_of_lt hLevel) 0
    simpa [canonicalSelectorSlice, answerProviderSlice, canonicalSelectorProviderBase,
      canonicalSelectorProviderSpan, Nat.add_mul, Nat.add_assoc, span, level, oracleBase, oracleWords] using hSlice
  have hSummary := (twoSummary_blocks_le_slot (jStar := jStar) hj).trans hSlot
  have hLegacyFrame := (twoSummary_frames_le_slot hj hJStar.le).trans hSlot
  have hStack : canonicalSelectorStackWords jStar (j - jStar) ≤ span := by
    rw [canonical_selector_stack_words_eq]
    exact (twoSummary_stack_le_slot hj hJStar.le).trans hSlot
  have hComponent := hAdmission.room.component level hLevel.le H
  have hLegacy := leaf_terminal_summary_workspace_valid hStage hComponent hAdmission.room.moduli
    (hOracleEnd.trans hAdmission.frontier) hSummary hPairRoom hLegacyFrame hStack
  have hDescWords := (directGenerator_descriptors_le_slot hj hJStar.le).trans hSlot
  have hFrameWords := (directGenerator_frames_le_slot hj hJStar.le).trans hSlot
  have hDF : ws.generator.descriptors + ws.generator.descriptorWords ≤ ws.generator.frames := by
    change H + 10 * span + directEntryDescriptorWords jStar (j - jStar) ≤ H + 11 * span
    omega
  have hFS : ws.generator.frames + ws.generator.frameWords ≤ ws.generator.stream := by
    change H + 11 * span + directEntryFrameWords jStar (j - jStar) ≤ H + 12 * span
    omega
  have hValid : ws.Valid j jStar oracleBase oracleWords B :=
    ⟨hLegacy.summaryStart, hLegacy.pairsStart, hLegacy.geometryEnd, hLegacy.preorderEnd,
      hLegacy.moduliEnd, hLegacy.pairsEnd, hDF, hFS, hLegacy.streamEnd, hLegacy.stackEnd,
      hLegacy.oracleEnd, hLegacy.bound⟩
  have hScratchFit : Fits W ws.scratchEnd := hAdmission.scratch.of_le hOracleEnd
  have hStackEnd : ws.stack + ws.stackWords ≤ ws.scratchEnd :=
    hValid.stackEnd.trans hValid.oracle_le_scratchEnd
  have hStreamEnd : ws.generator.stream + ws.generator.streamWords ≤ ws.scratchEnd :=
    hValid.streamEnd.trans ((Nat.le_add_right ..).trans hStackEnd)
  have hSummaryEnd : ws.summaries + truncationBlocks j jStar ≤ ws.scratchEnd :=
    hValid.pairsStart.trans (hValid.pairs_le_oracle.trans hValid.oracle_le_scratchEnd)
  have hRecordWidth : lagrangeWidth j ≤ 2 * (lagrangeWidth jStar + lagrangeWidth j) := by omega
  have hRecordEnd : ws.pairs + lagrangeWidth j ≤ ws.scratchEnd :=
    ((Nat.add_le_add_left hRecordWidth _).trans hValid.pairsEnd).trans <|
      hValid.descriptors_le_frames.trans (hValid.frames_le_stream.trans ((Nat.le_add_right ..).trans hStreamEnd))
  have hReadonly : ws.readonlyEnd ≤ ws.scratchEnd := hValid.summaryStart.trans <|
    (Nat.le_add_right ..).trans hSummaryEnd
  have hGeomEnd := hValid.geometryEnd.trans hReadonly
  have hModEnd := hValid.moduliEnd.trans hReadonly
  have hComponentModuli : prepComponentModuliBase H J jStar (level + 1) ≤ ws.moduli := by
    change prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span at hComponent
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at hComponent
    change _ ≤ H + span
    omega
  have hTreeEnd : ws.preorder + directFinalSummaryPreorderWords J jStar level ≤ ws.moduli := by
    apply le_trans _ hComponentModuli
    change prepComponentCandidateBase H J jStar (level + 1) level + 1 + _ ≤ _
    by_cases hRoot : level = 0
    · have hWide := directComponentWidePreorder_le_stack (H := H) (count := level + 1)
        (hJStar.trans_le hTop)
      have hStackMod : prepComponentStackBase H J jStar (level + 1) 0 ≤
          prepComponentModuliBase H J jStar (level + 1) := by
        simp only [hRoot, prepComponentStackBase, prepComponentModuliBase, prepComponentCandidateBase,
          prepComponentPathStride, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_add]
        omega
      simpa only [directFinalSummaryPreorderWords, hRoot, Nat.zero_mul, Nat.sub_zero, ite_true,
        ← Nat.add_assoc] using hWide.trans hStackMod
    · simpa only [directFinalSummaryPreorderWords, ite_eq_right hRoot, Nat.add_zero, Fin.val_last] using
        (canonical_prep_path_ends_before_moduli (H := H) (Fin.last level) hTop hJStar.le).1
  have hGeneratorWs : ws.generator = directSelectorUnitWorkspace j jStar ws.generator.descriptors
      ws.generator.frames ws.generator.stream ws.generator.streamWords := rfl
  have hGenerator : DirectGeneratorBounds W B j jStar (directFinalSummaryPreorderWords J jStar level)
      ws.generator.streamWords (directTreeEntryWorkspace ws.preorder ws.moduli ws.generator) := by
    have hTreeBound : ws.preorder + directFinalSummaryPreorderWords J jStar level ≤ ws.scratchEnd :=
      hTreeEnd.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hModEnd))
    apply direct_tree_entry_bounds hGeneratorWs hLevels (hScratchFit.of_le hTreeBound)
      (hScratchFit.of_le ((Nat.le_add_right ..).trans hModEnd)) (hScratchFit.of_le hStreamEnd)
      (hTreeBound.trans hValid.bound) (hModEnd.trans hValid.bound) (hStreamEnd.trans hValid.bound) hDF hFS
    · exact Or.inr (hTreeEnd.trans (by change H + span ≤ H + 10 * span; omega))
    · exact Or.inr (hValid.moduliEnd.trans (by change H + 3 * span ≤ H + 10 * span; omega))
  have hStreamRoom : twoSummaryStreamWords j jStar ≤ ws.generator.streamWords := by
    change twoSummaryStreamWords j jStar ≤ span
    simpa only [twoSummaryStreamWords, Nat.mul_assoc] using
      (twoSummary_stream_budget_le_slot hj hJStar.le).trans hSlot
  have hRootWidth : lagrangeWidth J ≤ 2 * W := by simpa only [two_mul] using hAdmission.rootWidth
  have hCutWidth := (direct_tree_descendant_width_lt (hJStar.trans_le hTop) hRootWidth).le
  have hDescendant (hPos : 0 < level) : lagrangeWidth j < W := by
    have hMul := Nat.mul_pos hPos hStar
    exact direct_tree_descendant_width_lt (show j < J by dsimp [j]; omega) hRootWidth
  obtain ⟨hAlphabetBits, hCutoffPayload⟩ := directFinalSummary_alphabet_le hAdmission.summaryWidth
  have hRadix : Fits W (componentSharedRadix J jStar level) := by
    have hShared : componentSharedRadix J jStar level ≤ componentPairRadix J jStar level := by
      unfold componentSharedRadix componentPairRadix pairBits
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    apply hAdmission.setup.components.of_le
    change componentSharedRadix J jStar level ≤ 2 ^ componentBits J jStar (level + 1)
    rw [component_pow_succ]
    exact hShared.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hLookupFit : Fits W (2 ^ leafTerminalSummaryLookupDepth jStar level) :=
    hAdmission.moduli.of_le (Nat.pow_le_pow_right two_pos
      (hLookup.trans ((Nat.sub_le j jStar).trans (hTop.trans (Nat.le_succ _)))))
  have hCoordinatesFit : Fits W (leafTerminalCoordinateCount jStar (alphabetBits jStar level)) :=
    hLookupFit.of_le ((Nat.le_mul_of_pos_left _ (by unfold stageFieldDegree; omega)).trans
      (direct_final_summary_coordinate_offsets jStar level).le)
  exact
    { workspace := hValid
      generator := hGenerator
      preorder_end := hTreeEnd
      stream_room := hStreamRoom
      scratch_fit := hScratchFit
      stack_fit := hScratchFit.of_le hStackEnd
      summary_fit := hScratchFit.of_le hSummaryEnd
      record_fit := hScratchFit.of_le hRecordEnd
      geometry_fit := hScratchFit.of_le hGeomEnd
      stage := hJStar
      stage_bits := by
        have hField := hAdmission.field
        change 4 * (J + 1) < W at hField
        omega
      power := hAdmission.moduli
      square := hRootLevels.scalar.of_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
      parent_width := (directFinalSummary_width_mono hTop).trans hRootWidth
      descendant_width := hDescendant
      cutoff_width := hCutWidth
      degree := hDegree
      cutoff_degree := ((Nat.mul_le_mul_left 4 (Nat.succ_le_succ hJStar.le)).trans hDegree.le).trans_lt
        Nat.lt_two_pow_self
      alphabet_bits := hAlphabetBits
      cutoff_payload := hCutoffPayload
      shared_radix := hRadix
      lookup_le := hLookup
      lookup_fit := hLookupFit
      coordinates_fit := hCoordinatesFit
      summary_width := hAdmission.summaryWidth
      span_pos := hSpan }

/-- As the database size grows, the same fixed lookup fits at every leaf. -/
theorem eventually_direct_final_summary_bounds {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop, ∀ (W B T : ℕ) (b : Fin (t + 1)), DirectWideAdmission n t jStar W B T b →
      DirectFinalSummaryBounds n t jStar W B b := by
  let maxDepth := Nat.clog 2 (t + 1)
  let lookupBudget := ∑ b : Fin (t + 1), leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b)
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually
    (eventually_ge_atTop (maxDepth * jStar + lookupBudget))] with n hJ
  intro W B T b hAdmission
  apply direct_final_summary_bounds_of_lookup ht hStar hAdmission
  have hBudget : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤ lookupBudget :=
    single_le_sum (f := fun k : Fin (t + 1) => leafTerminalSummaryLookupDepth jStar (serverLeafLevel t k))
      (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hLevel : (serverLeafLevel t b + 1) * jStar ≤ maxDepth * jStar :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (server_leaf_level_lt_clog ht b))
  rw [Nat.succ_mul] at hLevel
  change maxDepth * jStar + lookupBudget ≤ firstTreeStage n at hJ
  omega

namespace DirectFinalSummaryBounds

variable {n t jStar W B : ℕ} {b : Fin (t + 1)}

/-- Every summary word is written below the completion record and the frontier. -/
theorem summary_end (h : DirectFinalSummaryBounds n t jStar W B b) :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    let ws := directLeafFinalSummaryWorkspace n t jStar W b
    ws.summaries + truncationBlocks j jStar ≤ ws.pairs ∧
      Fits W (ws.summaries + truncationBlocks j jStar) ∧ ws.summaries + truncationBlocks j jStar ≤ B :=
  ⟨h.workspace.pairsStart, h.summary_fit, h.workspace.pairsStart.trans <|
    h.workspace.pairs_le_oracle.trans (h.workspace.oracle_le_scratchEnd.trans h.workspace.bound)⟩

/-- A completed record cannot overwrite any retained terminal position row. -/
theorem record_disjoint (h : DirectFinalSummaryBounds n t jStar W B b) :
    let j := firstTreeStage n - serverLeafLevel t b * jStar
    let ws := directLeafFinalSummaryWorkspace n t jStar W b
    ∀ ν : Fin (truncationBlocks j jStar),
      DisjointWords ws.pairs (lagrangeWidth j)
        (terminalSelectorPositionBase ws.geometry j jStar ν.val) (lagrangeWidth jStar) := by
  intro j ws ν
  have hPositions := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
  rw [Nat.succ_mul] at hPositions
  exact Or.inr ((show terminalSelectorPositionBase ws.geometry j jStar ν.val + lagrangeWidth jStar ≤
      ws.geometry + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar by
    unfold terminalSelectorPositionBase
    omega).trans (h.workspace.geometryEnd.trans h.workspace.readonly_le_pairs))

/-- The nonroot provider's factor source is above the completed final record. -/
theorem record_disjoint_factor_source (h : DirectFinalSummaryBounds n t jStar W B b) :
    let level := serverLeafLevel t b
    let j := firstTreeStage n - level * jStar
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    let ws := directLeafFinalSummaryWorkspace n t jStar W b
    DisjointWords (canonicalNonrootRegions H span level).factors.source (2 * lagrangeWidth j)
      ws.pairs (lagrangeWidth j) := by
  intro level j H span ws
  have hRecord : ws.pairs + lagrangeWidth j ≤ ws.generator.descriptors :=
    (Nat.add_le_add_left (by omega : lagrangeWidth j ≤ 2 * (lagrangeWidth jStar + lagrangeWidth j)) _).trans
      h.workspace.pairsEnd
  apply Or.inr (hRecord.trans ?_)
  change H + 10 * span ≤ H + (16 + 20 * level + 12) * span
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- The decoded shared payload fits the physical word used by the completion call. -/
theorem packed_shared_fit (h : DirectFinalSummaryBounds n t jStar W B b)
    {j : ℕ} (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels) :
    let shared := (((configuration tower trunc hStar).stage j hj).labels.path p.1).sharedPositions
    Fits W (packedSharedCode u.letterCoord shared p.2).val := by
  intro shared
  have hBound := canonicalComponentShared_bound u tower trunc hStar hj p.1
  dsimp only at hBound
  rw [← pow_mul] at hBound
  exact ((packedSharedCode u.letterCoord shared p.2).isLt.trans_le hBound).trans h.shared_radix

end DirectFinalSummaryBounds

end DesignPIR.Lib.RTreeTime
