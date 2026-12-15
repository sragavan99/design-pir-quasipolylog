import DesignPIR.Lib.RTwoTime.DirectEntryGenerator
import DesignPIR.Lib.TwoServers.SummaryBounds

/-! Address bounds and persistent inputs for the two-server direct entry generator. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RAddr Summaries SummariesAlt Tables TwoServers

open private entry_levels_le_stage_cube one_le_stage_cube stage_small_le_pow stage_pow_le_slot
  from DesignPIR.Lib.TwoServers.SummaryBounds

/-- Eight words per level, including the initial frame, fit the existing slot. -/
theorem directGenerator_eight_word_frames_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hCut : jStar ≤ J) :
    8 * (entryLevelCount jStar (J - jStar) + 1) ≤ twoSummarySlotWords J := by
  apply stage_pow_le_slot (exponent := 32 * J ^ 3) (by omega)
  apply stage_small_le_pow
  have hLevels := entry_levels_le_stage_cube hJ hCut
  have hCube := one_le_stage_cube hJ
  omega

/-- Eight words per descriptor level fit its own slot. -/
theorem directGenerator_eight_word_descriptors_le_slot {J jStar : ℕ}
    (hJ : 1 ≤ J) (hCut : jStar ≤ J) :
    8 * entryLevelCount jStar (J - jStar) ≤ twoSummarySlotWords J :=
  (Nat.mul_le_mul_left 8 (Nat.le_succ _)).trans (directGenerator_eight_word_frames_le_slot hJ hCut)

/-- The widened descriptors also fit their existing slot. -/
theorem directGenerator_descriptors_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hCut : jStar ≤ J) :
    directEntryDescriptorWords jStar (J - jStar) ≤ twoSummarySlotWords J := by
  have hWords (d : ℕ) : directEntryDescriptorWords jStar d ≤ 8 * entryLevelCount jStar d := by
    cases d with
    | zero => simp [directEntryDescriptorWords, entryLevelCount]
    | succ d =>
      simp only [directEntryDescriptorWords, entryLevelCount]
      omega
  exact (hWords _).trans (directGenerator_eight_word_descriptors_le_slot hJ hCut)

/-- The direct generator can reserve its exact frame length without moving the stream. -/
theorem directGenerator_frames_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hCut : jStar ≤ J) :
    directEntryFrameWords jStar (J - jStar) ≤ twoSummarySlotWords J := by
  simpa only [directEntryFrameWords] using directGenerator_eight_word_frames_le_slot hJ hCut

/-- The widened preorder array and stage moduli are read-only inputs shared by successive
entry evaluations. -/
structure DirectGeneratorMemory (ws : TwoSummaryWorkspace) (path : DecodedPath) (W J : ℕ)
    (mem : ℕ → ℕ) : Prop where
  tree : Block.HoldsList ws.tree (wideRootWorkspaceWords W path) mem
  moduli : EntryModuliAt ws.moduli J mem

/-- A write to a region disjoint from the two read-only arrays preserves their contents. -/
theorem DirectGeneratorMemory.frame {ws : TwoSummaryWorkspace} {path : DecodedPath}
    {W J base words : ℕ} {mem after : ℕ → ℕ} (h : DirectGeneratorMemory ws path W J mem)
    (ht : DisjointWords base words ws.tree (wideRootWorkspaceWords W path).length)
    (hm : DisjointWords base words ws.moduli (J + 1))
    (hf : ∀ a, OutsideWords base words a → after a = mem a) :
    DirectGeneratorMemory ws path W J after := by
  refine ⟨h.tree.frame ?_, ?_⟩
  · intro a ha hb
    apply hf
    unfold DisjointWords at ht
    unfold OutsideWords
    omega
  · intro k hk
    rw [hf _ (outside_words_of_disjoint hm (Nat.lt_succ_of_le hk)), h.moduli k hk]

/-- Summary output stores preserve the generator input when the output and source arrays
are disjoint. -/
theorem DirectGeneratorMemory.store {ws : TwoSummaryWorkspace} {path : DecodedPath}
    {W J base words a v : ℕ} {mem : ℕ → ℕ} (h : DirectGeneratorMemory ws path W J mem)
    (ht : DisjointWords base words ws.tree (wideRootWorkspaceWords W path).length)
    (hm : DisjointWords base words ws.moduli (J + 1))
    (ha : base ≤ a) (hb : a < base + words) :
    DirectGeneratorMemory ws path W J (Function.update mem a v) := by
  apply h.frame ht hm
  intro k hk
  apply Function.update_of_ne
  unfold OutsideWords at hk
  omega

/-- The exact write ranges of the direct generator, the read-only inputs and the
interpreter stack lie within one common frontier. -/
structure DirectGeneratorBounds (W L J jStar treeWords streamWords : ℕ) (ws : TwoSummaryWorkspace) : Prop where
  numeric : EntryLevelsFit W J
  treeFits : Fits W (ws.tree + treeWords)
  moduliFit : Fits W (ws.moduli + J)
  descriptorsFit : Fits W (ws.descriptors + directEntryDescriptorWords jStar (J - jStar))
  framesFit : Fits W (ws.frames + directEntryFrameWords jStar (J - jStar))
  streamFits : Fits W (ws.stream + streamWords)
  treeBelow : ws.tree + treeWords ≤ L
  moduliBelow : ws.moduli + J + 1 ≤ L
  descriptorsBelow : ws.descriptors + directEntryDescriptorWords jStar (J - jStar) ≤ L
  framesBelow : ws.frames + directEntryFrameWords jStar (J - jStar) ≤ L
  streamBelow : ws.stream + streamWords ≤ L
  scratchStart : ws.scratch ≤ ws.descriptors
  descriptorsEnd : ws.descriptors + directEntryDescriptorWords jStar (J - jStar) ≤ ws.frames
  framesEnd : ws.frames + directEntryFrameWords jStar (J - jStar) ≤ ws.stream
  streamEnd : ws.stream + streamWords ≤ ws.stack
  stackEnd : ws.stack + ws.stackWords ≤ ws.scratch + ws.scratchWords
  scratchTree : DisjointWords ws.scratch ws.scratchWords ws.tree treeWords
  scratchModuli : DisjointWords ws.scratch ws.scratchWords ws.moduli (J + 1)

/-- In the standard layout, each widened generator region stays in its original slot.
The complete physical preorder must end before the summary output. -/
theorem directGeneratorBounds_of_workspace {W L J jStar base tree positions treeWords streamWords : ℕ}
    (hCut : 1 ≤ jStar) (hStage : jStar ≤ J) (hDegree : stageFieldDegree J < W)
    (hTree : tree + treeWords ≤ base) (hStream : streamWords ≤ twoSummarySlotWords J)
    (hFit : Fits W (twoSummaryWorkspaceEnd J jStar base))
    (hBelow : twoSummaryWorkspaceEnd J jStar base ≤ L) :
    DirectGeneratorBounds W L J jStar treeWords streamWords
      (twoSummaryWorkspace J jStar base tree positions) := by
  let S := twoSummarySlotWords J
  let A := base + truncationBlocks J jStar
  let desc := directEntryDescriptorWords jStar (J - jStar)
  let frames := directEntryFrameWords jStar (J - jStar)
  have hJ := hCut.trans hStage
  have hDesc : desc ≤ S := directGenerator_descriptors_le_slot hJ hStage
  have hFrames : frames ≤ S := directGenerator_frames_le_slot hJ hStage
  have hMod := twoSummary_moduli_le_slot hJ
  have hFits : Fits W (A + 5 * S) := hFit
  have hEnd : A + 5 * S ≤ L := hBelow
  have hFitsSlot : Fits W S := hFits.of_le (by omega)
  change streamWords ≤ S at hStream
  change J + 1 ≤ S at hMod
  have hTreeEnd : tree + treeWords ≤ A + 5 * S := by dsimp [A]; omega
  have hModEnd : A + 4 * S + J + 1 ≤ A + 5 * S := by omega
  have hDescEnd : A + desc ≤ A + S := Nat.add_le_add_left hDesc A
  have hFrameEnd : A + S + frames ≤ A + 2 * S := by omega
  have hStreamEnd : A + 2 * S + streamWords ≤ A + 3 * S := by omega
  refine
    { numeric := twoSummary_entry_levels_fit hJ hFitsSlot hDegree
      treeFits := hFits.of_le hTreeEnd
      moduliFit := hFits.of_le (show A + 4 * S + J ≤ A + 5 * S by omega)
      descriptorsFit := hFits.of_le (show A + desc ≤ A + 5 * S by omega)
      framesFit := hFits.of_le (show A + S + frames ≤ A + 5 * S by omega)
      streamFits := hFits.of_le (show A + 2 * S + streamWords ≤ A + 5 * S by omega)
      treeBelow := hTreeEnd.trans hEnd
      moduliBelow := hModEnd.trans hEnd
      descriptorsBelow := (show A + desc ≤ A + 5 * S by omega).trans hEnd
      framesBelow := (show A + S + frames ≤ A + 5 * S by omega).trans hEnd
      streamBelow := (show A + 2 * S + streamWords ≤ A + 5 * S by omega).trans hEnd
      scratchStart := le_rfl
      descriptorsEnd := hDescEnd
      framesEnd := hFrameEnd
      streamEnd := hStreamEnd
      stackEnd := by change A + 3 * S + S ≤ A + 4 * S; omega
      scratchTree := Or.inr (hTree.trans (Nat.le_add_right ..))
      scratchModuli := Or.inl le_rfl }

/-- Turn the generator's precise three-region frame into the two preservation facts
required by the summary-entry evaluator. -/
theorem DirectGeneratorBounds.preserve {W L J jStar treeWords streamWords : ℕ} {ws : TwoSummaryWorkspace}
    {mem after : ℕ → ℕ} (h : DirectGeneratorBounds W L J jStar treeWords streamWords ws)
    (hf : ∀ a, OutsideWords ws.descriptors (directEntryDescriptorWords jStar (J - jStar)) a →
      OutsideWords ws.frames (directEntryFrameWords jStar (J - jStar)) a →
      OutsideWords ws.stream streamWords a → after a = mem a) :
    (∀ a, OutsideWords ws.scratch ws.scratchWords a → after a = mem a) ∧
      ∀ k < ws.stackWords, after (ws.stack + k) = mem (ws.stack + k) := by
  have hd := h.descriptorsEnd
  have hfEnd := h.framesEnd
  have hg := h.streamEnd
  have hStart := h.scratchStart
  have hEnd := h.stackEnd
  refine ⟨?_, ?_⟩
  · intro a ha
    apply hf <;> unfold OutsideWords at * <;> omega
  · intro k _
    apply hf <;> apply Or.inr <;> omega

/-- In the standard layout the direct summary output lies between the read-only
preorder array and the modulus table. -/
theorem directGeneratorMemory_store_of_workspace {W J jStar base tree positions a v : ℕ}
    {path : DecodedPath} {mem : ℕ → ℕ}
    (h : DirectGeneratorMemory (twoSummaryWorkspace J jStar base tree positions) path W J mem)
    (hTree : tree + (wideRootWorkspaceWords W path).length ≤ base)
    (ha : base ≤ a) (hb : a < base + truncationBlocks J jStar) :
    DirectGeneratorMemory (twoSummaryWorkspace J jStar base tree positions) path W J
      (Function.update mem a v) := by
  exact h.store (words := truncationBlocks J jStar) (Or.inr hTree)
    (Or.inl (Nat.le_add_right ..)) ha hb

/-- Scratch writes in a generator call preserve the input for the next coordinate. -/
theorem directGeneratorMemory_scratch_of_bounds {W L J jStar streamWords : ℕ} {ws : TwoSummaryWorkspace}
    {path : DecodedPath} {mem after : ℕ → ℕ}
    (h : DirectGeneratorBounds W L J jStar (wideRootWorkspaceWords W path).length streamWords ws)
    (hmem : DirectGeneratorMemory ws path W J mem)
    (hf : ∀ a, OutsideWords ws.scratch ws.scratchWords a → after a = mem a) :
    DirectGeneratorMemory ws path W J after :=
  hmem.frame h.scratchTree h.scratchModuli hf

end DesignPIR.Lib.RTwoTime
