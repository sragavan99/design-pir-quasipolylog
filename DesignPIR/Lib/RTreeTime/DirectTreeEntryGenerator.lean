import DesignPIR.Lib.RTreeTime.DirectSelectorUnitEntry
import DesignPIR.Lib.RTwoTime.DirectGeneratorCompose

/-! Instantiate the widened entry generator on a TREE truncation path. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RAddr RTwoTime Summaries SummariesAlt Tables TwoServers

/-- The nine input words survive the generator and serve the next selector call. -/
structure DirectTreeEntryInput (j jStar ordinal mask tree modBase : ℕ)
    (ws : SelectorUnitEntryWorkspace) (x : Data 64) : Prop where
  bottom_reg : x.regs 0 = jStar
  top_reg : x.regs 1 = j
  ordinal_reg : x.regs 2 = ordinal
  mask_reg : x.regs 3 = mask
  tree_reg : x.regs 4 = tree
  moduli_reg : x.regs 5 = modBase
  descriptors_reg : x.regs 6 = ws.descriptors
  frames_reg : x.regs 7 = ws.frames
  stream_reg : x.regs 8 = ws.stream

/-- Use TREE's generator areas in the common staging contract. The caller owns the
interpreter stack separately. -/
def directTreeEntryWorkspace (tree modBase : ℕ) (ws : SelectorUnitEntryWorkspace) : TwoSummaryWorkspace where
  tree := tree
  moduli := modBase
  descriptors := ws.descriptors
  frames := ws.frames
  stream := ws.stream
  stack := ws.stream + ws.streamWords
  positions := 0
  query := 0
  scratch := ws.descriptors
  scratchWords := ws.stream + ws.streamWords - ws.descriptors
  stackWords := 0

/-- Fitted source and scratch endpoints give the workspace bounds for both path layouts. -/
theorem direct_tree_entry_bounds {W L j jStar tree modBase treeWords : ℕ}
    {ws : SelectorUnitEntryWorkspace}
    (hws : ws = directSelectorUnitWorkspace j jStar ws.descriptors ws.frames ws.stream ws.streamWords)
    (hNum : EntryLevelsFit W j) (hTreeFit : Fits W (tree + treeWords))
    (hModFit : Fits W (modBase + j)) (hStreamFit : Fits W (ws.stream + ws.streamWords))
    (hTreeBound : tree + treeWords ≤ L) (hModBound : modBase + j + 1 ≤ L)
    (hStreamBound : ws.stream + ws.streamWords ≤ L)
    (hDF : ws.descriptors + ws.descriptorWords ≤ ws.frames)
    (hFS : ws.frames + ws.frameWords ≤ ws.stream)
    (hTreeSep : DisjointWords ws.descriptors (ws.stream + ws.streamWords - ws.descriptors) tree treeWords)
    (hModSep : DisjointWords ws.descriptors (ws.stream + ws.streamWords - ws.descriptors) modBase (j + 1)) :
    DirectGeneratorBounds W L j jStar treeWords ws.streamWords (directTreeEntryWorkspace tree modBase ws) := by
  have hd : ws.descriptorWords = directEntryDescriptorWords jStar (j - jStar) :=
    congrArg SelectorUnitEntryWorkspace.descriptorWords hws
  have hf : ws.frameWords = directEntryFrameWords jStar (j - jStar) :=
    congrArg SelectorUnitEntryWorkspace.frameWords hws
  have hD : ws.descriptors + directEntryDescriptorWords jStar (j - jStar) ≤ ws.stream + ws.streamWords := by
    rw [← hd]
    omega
  have hF : ws.frames + directEntryFrameWords jStar (j - jStar) ≤ ws.stream + ws.streamWords := by
    rw [← hf]
    omega
  exact
    { numeric := hNum
      treeFits := hTreeFit
      moduliFit := hModFit
      descriptorsFit := hStreamFit.of_le hD
      framesFit := hStreamFit.of_le hF
      streamFits := hStreamFit
      treeBelow := hTreeBound
      moduliBelow := hModBound
      descriptorsBelow := hD.trans hStreamBound
      framesBelow := hF.trans hStreamBound
      streamBelow := hStreamBound
      scratchStart := le_rfl
      descriptorsEnd := hd ▸ hDF
      framesEnd := hf ▸ hFS
      streamEnd := le_rfl
      stackEnd := by
        change ws.stream + ws.streamWords + 0 ≤ ws.descriptors + (ws.stream + ws.streamWords - ws.descriptors)
        omega
      scratchTree := hTreeSep
      scratchModuli := hModSep }

/-- Admission of the split root gives strictly more physical bits than any descendant
needs for its complete one-word mask. -/
theorem direct_tree_descendant_width_lt {W root descendant : ℕ} (hStage : descendant < root)
    (hWidth : lagrangeWidth root ≤ 2 * W) : lagrangeWidth descendant < W := by
  have hPower : 2 ^ root ≤ W := by
    unfold lagrangeWidth at hWidth
    rw [pow_succ'] at hWidth
    omega
  calc
    lagrangeWidth descendant < 2 ^ (descendant + 1) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    _ ≤ 2 ^ root := Nat.pow_le_pow_right two_pos hStage
    _ ≤ W := hPower

private theorem directTreeTraversal_preservesInput :
    ∀ i : Fin 64, i.val < 9 → directEntryTraversalCode.Preserves i := by decide

set_option maxHeartbeats 1400000 in
/-- The split-root TREE input produces the exact path entry stream and preserves all
memory outside the declared generator areas. -/
theorem direct_tree_root_entry_generator_execBounded {W L j jStar tree modBase : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hc : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar))) {ws : SelectorUnitEntryWorkspace} {x : Data 64}
    (hInput : DirectTreeEntryInput j jStar ν.val (entryMask u) tree modBase ws x)
    (hWs : ws = directSelectorUnitWorkspace j jStar ws.descriptors ws.frames ws.stream ws.streamWords)
    (hDepth : jStar < j) (hBits : j + 1 < W) (hWidth : lagrangeWidth j ≤ 2 * W)
    (hChildWidth : lagrangeWidth (j - 1) ≤ W) (hDegree : stageFieldDegree j ≤ W)
    (hSource : Block.HoldsList tree
      (wideRootWorkspaceWords W (decodedPathOfTrace (j - jStar) (construction.label η).val)) x.mem)
    (hModuli : EntryModuliAt modBase j x.mem)
    (hBounds : DirectGeneratorBounds W L j jStar
      (wideRootWorkspaceWords W (decodedPathOfTrace (j - jStar) (construction.label η).val)).length
      ws.streamWords (directTreeEntryWorkspace tree modBase ws))
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ ws.streamWords) :
    ∃ y, ExecBounded W L directCanonicalEntryGenerator x y (directCanonicalEntryTime jStar j) ∧
      DirectSelectorUnitGenerated W L ws (entryStream (pathEntryPlan construction η ν u) 0) x y := by
  let depth := j - jStar
  let trace := (construction.label η).val
  let path := decodedPathOfTrace depth trace
  let stream := entryStream (pathEntryPlan construction η ν u) 0
  let aux := directTreeEntryWorkspace tree modBase ws
  have hStageEq : jStar + depth = j := construction.stage_eq
  have hDepth' : 0 < depth := Nat.sub_pos_of_lt hDepth
  have hChildEq : jStar + (depth - 1) = j - 1 := by omega
  have hDegreeFit : Fits W (stageFieldDegree j) := hDegree.trans_lt Nat.lt_two_pow_self
  have hMem : DirectGeneratorMemory aux path W (jStar + depth) x.mem :=
    ⟨hSource, by rwa [hStageEq]⟩
  have hBounds' : DirectGeneratorBounds W L (jStar + depth) jStar (wideRootWorkspaceWords W path).length
      ws.streamWords aux := by rwa [hStageEq]
  obtain ⟨layout, a, haRun, hValid, hStaged, hTop, hRows, hDesc, hFrame, hFrameWords, hStream,
      hStreamWords, haChild, haEnd, haFrame, haRegs, haConstants⟩ :=
    direct_entry_stage_of_trace trace ν hDepth' hc.1 (construction.label η).property
      (by rwa [hStageEq]) (by rwa [hStageEq]) (by rwa [hChildEq]) (by rwa [hStageEq])
      hInput.bottom_reg (hInput.top_reg.trans hStageEq.symm) hInput.ordinal_reg
      hInput.tree_reg hInput.moduli_reg hInput.descriptors_reg hMem hBounds'
  have hLayoutTop : layout.top = j := hTop.trans hStageEq
  have hWords : entryWordsFromLevels layout.rows (a.regs 3) 0 = stream.map EntryInstruction.words := by
    rw [hRows, haRegs 3 (by decide), hInput.mask_reg]
    exact entry_words_path_entry_plan construction hc η ν u 0
  have hReady : directEntryReady W layout.top layout.rows (a.regs 3) := by
    rw [hTop, hRows, haRegs 3 (by decide), hInput.mask_reg, entry_mask_eq_finset_position_mask]
    exact directEntryReady_of_trace trace ν u (by rwa [hStageEq]) (by rwa [hStageEq])
  have hMaskFit : Fits W (a.regs 3) := by
    rw [haRegs 3 (by decide), hInput.mask_reg, entry_mask_eq_finset_position_mask]
    apply (finsetPositionMask_fits u).trans_le
    apply Nat.pow_le_pow_right two_pos
    apply le_trans _ hChildWidth
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) _
  obtain ⟨y, hyRun, hyEnd, hyStream, hyFrame⟩ := direct_entry_traversal_execBounded hValid
    ((haRegs 1 (by decide)).trans (hInput.top_reg.trans hLayoutTop.symm))
    ((haRegs 6 (by decide)).trans (hInput.descriptors_reg.trans hDesc.symm)) haEnd haChild
    ((haRegs 7 (by decide)).trans (hInput.frames_reg.trans hFrame.symm))
    ((haRegs 8 (by decide)).trans (hInput.stream_reg.trans hStream.symm)) haConstants hMaskFit hStaged
    hReady hWords (hStreamWords.symm ▸ hSpace)
  have hIterations : entryLevelIterations layout.rows ≤
      (3 * (depth + loweringCount jStar depth) + 1) * (2 * j) ^ (j ^ 2 / 2) := by
    rw [hRows]
    simpa only [depth, hStageEq] using entry_path_generator_iterations_le construction hc η ν u
  have hTime : ExecBounded W L directCanonicalEntryGenerator x y (directCanonicalEntryTime jStar j) := by
    apply (haRun.seq hyRun).mono
    rw [hLayoutTop, directCanonicalEntryTime, ite_eq_left hDepth]
    have hMul := Nat.mul_le_mul_right (directEntryWideStepTime j + 2) hIterations
    change (8 + directEntryLevelsTime jStar (depth - 1)) +
        (32 + entryLevelIterations layout.rows * (directEntryWideStepTime j + 2) + 2) ≤
      (8 + directEntryLevelsTime jStar (depth - 1) + 32) +
      (3 * (depth + loweringCount jStar depth) + 1) * (2 * j) ^ (j ^ 2 / 2) *
        (directEntryWideStepTime j + 2) + 2
    omega
  have hEnd : ws.stream + 8 * stream.length ≤ ws.stream + ws.streamWords := Nat.add_le_add_left hSpace _
  have hDescWords : ws.descriptorWords = directEntryDescriptorWords jStar depth :=
    congrArg SelectorUnitEntryWorkspace.descriptorWords hWs
  have hFrameWords' : ws.frameWords = directEntryFrameWords jStar depth :=
    congrArg SelectorUnitEntryWorkspace.frameWords hWs
  have hStreamBase : layout.streamBase = ws.stream := hStream
  refine ⟨y, hTime, hStreamBase ▸ hyEnd, hBounds.streamFits.of_le hEnd,
    hEnd.trans hBounds.streamBelow, hStreamBase ▸ hyStream, ?_, ?_⟩
  · intro i hi
    exact (hyRun.regs_eq (directTreeTraversal_preservesInput i hi)).trans (haRegs i hi)
  · intro p hd hf hs
    have hp : OutsideWords layout.frameBase layout.frameWords p := by rwa [hFrame, hFrameWords, ← hFrameWords']
    have hq : OutsideWords layout.streamBase layout.streamSpace p := by rwa [hStream, hStreamWords]
    exact (hyFrame p hp hq).trans (haFrame p (by rwa [← hDescWords]))

end DesignPIR.Lib.RTreeTime
