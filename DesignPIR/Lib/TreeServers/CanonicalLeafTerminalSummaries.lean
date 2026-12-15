import DesignPIR.Lib.TreeServers.LeafTerminalSummaryInit
import DesignPIR.Lib.TreeServers.CanonicalSelectorAncestry
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-! Write the leaf's terminal summaries using the accepted ancestor stream. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain TwoServers

private theorem leaf_packed_query_of_input
    {r W n jStar level b : ℕ} {mode : ServerSetupMode} (hMode : mode ≠ .prep)
    (q : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (payload : List ℕ)
    (bank : Fin 64 → Fin r) {x : Data r}
    (hx : AnswerLeafInvariant mode W n jStar level (n :: b :: (pack W q ++ payload)) (x.comap bank))
    (hW : 0 < W) :
    Block.HoldsList 3 (pack W q) x.mem ∧ 3 + (pack W q).length ≤ answerLeafHeader mode W n jStar level := by
  have hEnd : 3 + (pack W q).length ≤ answerLeafHeader mode W n jStar level := by
    rw [length_pack hW]
    cases mode with
    | prep => contradiction
    | online | direct => exact Nat.le_add_right .. 
  have hq : Block.HoldsList 3 (pack W q) (Data.init (n :: b :: (pack W q ++ payload)) : Data 64).mem := by
    intro i
    simpa [Block.HoldsList, Block.read, List.get_eq_getElem] using
      (Data.init_realizes_append (r := 64) [n, b] (pack W q) payload) i
  exact ⟨hq.frame (fun a _ ha => hx.inputMemory a (ha.trans_le hEnd)), hEnd⟩

/-- Set up the shared terminal writer, then fill the packed summary array. -/
noncomputable def canonicalLeafSummariesCode {r : ℕ} (banks : LeafPreparationBanks r)
    (scratch : Fin 64 → Fin r) (jStar level lookupDepth : ℕ)
    (native : Fin (leafPackedOracleRegisters level + 180) → Fin r) : Code Basis.standard r :=
  let m := alphabetBits jStar level
  .seq (leafTerminalSummaryInitCode banks scratch native jStar level m)
    ((finalTerminalPackedSummaryCode jStar m lookupDepth (leafPackedOracleRegs level)
      (leafPackedOracleProviderCode jStar (level + 1) level)).rename native)

set_option maxHeartbeats 3500000 in
open Classical in
theorem canonical_leaf_summaries_execBounded
    {n t jStar W j r lookupDepth : ℕ} {mode : ServerSetupMode} {b : Fin (t + 1)} (hMode : mode ≠ .prep)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (q : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1))) (payload : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (banks : LeafPreparationBanks r) (scratch : Fin 64 → Fin r)
    (native : Fin (leafPackedOracleRegisters (serverLeafLevel t b) + 180) → Fin r)
    (hScratch : scratch.Injective) (hNative : native.Injective) (hSeparate : ∀ i k, scratch i ≠ native k)
    (hScratchFold : ∀ i k, scratch i ≠ banks.fold k) (hScratchWork : ∀ i k, scratch i ≠ banks.work k)
    (hScratchComp : ∀ i, scratch i ≠ banks.component)
    (hNativeFold : ∀ i k, native i ≠ banks.fold k) (hNativeWork : ∀ i k, native i ≠ banks.work k)
    (hNativeComp : ∀ i, native i ≠ banks.component)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hb : CanonicalLeafPreparationBounds mode n t jStar W b) :
    let J := firstTreeStage n
    let d := serverLeafLevel t b
    let m := alphabetBits jStar d
    let H := answerLeafScratchBase mode W n jStar d
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    let L := H + n
    let cfg := configuration tower trunc hStar
    let ws := leafTerminalSummaryWorkspace H J jStar d span
    let N := targetLength J jStar (d + 1)
    let cost := canonicalSelectorProviderTime n jStar d
    ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span d) L →
    0 < span → Fits W (2 ^ (J + 1)) → Fits W (4 * (J + 1) ^ 2 + 32) →
    EntryLevelsFit W (jStar + (j - jStar)) →
    lagrangeWidth (jStar + (j - jStar)) < W → stageFieldDegree (jStar + (j - jStar)) < W →
    Fits W (2 ^ lookupDepth) → lookupDepth ≤ j - jStar →
    stageFieldDegree jStar * leafTerminalCoordinateCount jStar m < 2 ^ lookupDepth →
    summaryLength jStar (2 ^ m) ≤ W →
    ∀ {i : Fin (answerLeafComponents n jStar d * answerLeafLength n jStar d)} {origin x : Data r},
    onlineLeafSlot i.divNat = (u.leafLayout cfg hj).componentCoord (κ, p) →
    LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode)
      (input := n :: b.val :: (pack W q ++ payload)) (value := value) banks trunc hStar i origin x →
    CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := d) tower trunc hStar H i.divNat.val x.mem →
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := d) tower trunc hStar H span i.divNat.val x.mem →
    ∃ y, ExecBounded W L (canonicalLeafSummariesCode banks scratch jStar d lookupDepth native) x y
        (canonicalLeafSummaryTime j jStar N
          (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))) cost) ∧
      LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode)
        (input := n :: b.val :: (pack W q ++ payload)) (value := value) banks trunc hStar i origin y ∧
      LeafTerminalSummariesAt u cfg hj q κ p (native 0) (native 1) ws.summaries y ∧
      CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := d) tower trunc hStar H i.divNat.val y.mem ∧
      CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := d) tower trunc hStar H span i.divNat.val y.mem ∧
      (∀ a < H + 3 * span, y.mem a = x.mem a) := by
  have hStageEq := u.stage_eq
  subst j
  dsimp only
  intro hWorkspace hSpan hPower hSquare hLevels hWidth hDegree hLookup hLookupLe hOrdinal hSummaryWidth
    i origin x hSlot hx hDesc hScalar
  let J := firstTreeStage n
  let d := serverLeafLevel t b
  let j := J - d * jStar
  let m := alphabetBits jStar d
  let H := answerLeafScratchBase mode W n jStar d
  let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  let L := H + n
  let N := targetLength J jStar (d + 1)
  let cfg := configuration tower trunc hStar
  let ws := leafTerminalSummaryWorkspace H J jStar d span
  let words := canonicalSelectorHeaderWords J jStar H span H (H + span)
  let nativeCost := canonicalSelectorProviderTime n jStar d
  let stage := certifiedStage trunc hStar hj
  let letEq := congrArg (2 ^ ·) (alphabet_bits_eq J jStar d)
  let letter := u.letterCoord.trans (finCongr letEq)
  let shared := (stage.truncation.labels.path p.1).sharedPositions
  let record := sharedCompletionRecord letter shared p.2
  let pr := leafPackedOracleRegisters d
  let regs := leafPackedOracleRegs d
  let provider := leafPackedOracleProviderCode jStar (d + 1) d
  let ready := LeafTerminalSummaryReady d j jStar m W 3 N (recordCode letter record).val (recordPositionMask shared)
    (packedSharedCode letter shared p.2).val ws words x.mem
  have hLevel := server_leaf_level_lt_clog ht b
  have hStage : (d + 1) * jStar ≤ J :=
    ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hLevel)).trans hTree.le)
  have hStageTop : jStar + (j - jStar) = j := Nat.add_sub_of_le hj.le
  have hJ : j ≤ J := Nat.sub_le ..
  have hjPos : 1 ≤ j := hStar.trans hj.le
  have hWidthJ : lagrangeWidth j < W := hStageTop ▸ hWidth
  have hMax := hb.selector.parent_words d le_rfl
  change m < W ∧ m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W at hMax
  have hCutWidth : lagrangeWidth jStar ≤ W := by
    apply Nat.le_trans _ hWidthJ.le
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hj.le)) _
  have hMaskFits : Fits W (recordPositionMask shared) := by
    rw [← finset_position_mask_eq_record_position_mask]
    exact (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hWidthJ.le)
  have hComponent := hb.selector.room.component d hLevel.le H
  have hTable := hb.selector.room.moduli
  have hScalarRoom := (Nat.mul_le_mul_right (truncationBlocks J jStar) hLevel.le).trans hb.selector.room.scalars
  have hSlotVal := congrArg Fin.val hSlot
  obtain ⟨hPath, hGeometry, hMask, hPacked⟩ := hx.prepared.terminal_geometry tower trunc hStar u hj κ p hSlotVal hx.valid
  have hPacked' : x.mem (H + 6 * d + 5) = (packedSharedCode letter shared p.2).val := by
    refine hPacked.trans ?_
    change (packedSharedCode u.letterCoord shared p.2).val = _
    simp only [packedSharedCode, record_code_val, letter, Equiv.trans_apply, finCongr_apply,
      Fin.val_cast, alphabet_bits_eq]
    rfl
  have hCoordEq : Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)) =
      leafTerminalCoordinateCount jStar m := Fintype.card_congr
    (Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => letter)
  have hCutDegree : 1 ≤ stageFieldDegree jStar := by unfold stageFieldDegree; omega
  have hCoordFits := hLookup.of_le (show leafTerminalCoordinateCount jStar m ≤ 2 ^ lookupDepth from
    (Nat.le_mul_of_pos_left _ hCutDegree).trans hOrdinal.le)
  obtain ⟨a, ha, haFrame, haBase, haCount, haCoord, haDegree, haReady, haMem⟩ :=
    leaf_terminal_summary_init_execBounded (W := W) (L := L) banks scratch native
      hScratch hNative hSeparate hScratchFold hScratchWork hScratchComp hNativeFold hNativeWork hNativeComp trunc hStar
      hx letter shared p.2 hMask hPacked' hStage hSpan hb.width_pos hb.selector.scratch hPower hSquare hCoordFits
      (hMax.1.trans Nat.lt_two_pow_self) hMaskFits (Nat.pow_lt_pow_right (by decide) hMax.1)
      (hMax.2.trans' (Nat.mul_le_mul_left _ (le_max_right ..))) le_rfl hComponent hTable hWorkspace
  have hSummaryLen : summaryLength jStar (Fintype.card u.Alphabet) ≤ W := by
    rw [(Fintype.card_congr letter).trans (Fintype.card_fin _)]
    exact hSummaryWidth
  have hProviderBase : ∀ a, a < ws.readonlyEnd → a < canonicalSelectorProviderBase H span := by
    intro a ha
    exact ha.trans_le (hWorkspace.readonly_le_pairs.trans hWorkspace.pairs_le_oracle)
  have hExact : ∀ mem, (∀ a, a < ws.readonlyEnd → mem a = x.mem a) →
      ExactSelectorTableProvider (W := W) (L := L) (cost := nativeCost)
        (base := canonicalSelectorProviderBase H span) (span := canonicalSelectorProviderSpan span d)
        u.task u.arity_le u.diamond κ u.queryCoord letter (recursiveSelectorProviderSlots 7 d).tableRegs
        (canonicalSelectorTableCode jStar (d + 1) d)
        (SelectorHeaderReady (recursiveSelectorProviderSlots 7 d).global words (canonicalSelectorProviderBase H span) mem) := by
    intro mem hm
    let z : Data r := ⟨x.regs, mem⟩
    have hzMem : ∀ a < H + 2 * span, z.mem a = x.mem a := by
      intro a ha
      apply hm
      change a < H + 3 * span
      omega
    have hzPrepared := hx.prepared.frame_slices (y := z) hComponent hTable (fun _ => rfl) (fun _ => rfl) hzMem
    have hzDesc := hDesc.frame_slice hComponent (fun a _ ha => hzMem a (ha.trans_le (show H + span ≤ H + 2 * span by omega)))
    have hzScalar := hScalar.frame_slice hScalarRoom (fun a _ ha => hm a ha)
    have hzExact := canonical_selector_provider_of_retained_ancestors (W := W) (L := L)
      tower trunc hStar u hj hu κ p hn ht hTree hb.selector le_rfl hSlotVal hzPrepared hx.valid hzDesc hzScalar
    intro z' mask hmask rec hz' hmask' hrec'
    apply hzExact z' mask hmask rec hz' hmask'
    refine hrec'.trans ?_
    simp only [record_code_val, letter, Equiv.trans_apply, finCongr_apply, Fin.val_cast, alphabet_bits_eq]
    rfl
  have hProvider := leaf_packed_oracle_exact_provider (queryBase := 3) (W := W) (L := L) (cost := nativeCost)
    u.task u.arity_le u.diamond κ u.queryCoord letter (fun a => a < ws.readonlyEnd) x.mem hProviderBase hExact
  have hProviderRecord := leaf_packed_oracle_record_preserved jStar (d + 1) d
  obtain ⟨hQuery, hQueryEnd⟩ := leaf_packed_query_of_input hMode q payload banks.fold hx.fold.input_frame hb.width_pos
  have hQueryReady : 3 + (pack W q).length ≤ ws.readonlyEnd := hQueryEnd.trans (by
    change answerLeafHeader mode W n jStar d ≤
      answerLeafHeader mode W n jStar d + 1 + packedWordCount W (answerLeafLength n jStar d) + 3 * span
    omega)
  have hShape := geometryWorkspace_decodedPathOfTrace stage.trace_valid.1 (stage.trace.label p.1).val
    (stage.trace.label p.1).property
  have hPathEnd : ws.preorder + (decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val).workspaceWords.length ≤
      ws.readonlyEnd := by rw [hShape.length_words]; exact hWorkspace.preorderEnd
  have hGeometryLen : ((decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val).geometryWords jStar).length ≤
      truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar := by
    rw [hShape.geometry_length]
    rfl
  have hMod : EntryModuliAt ws.moduli (jStar + (j - jStar)) x.mem :=
    fun a ha' => (hx.prepared.modulus hx.valid).2.2 a (ha'.trans (hStageTop.le.trans hJ))
  have hStream (ν : Fin (truncationBlocks j jStar)) (m' : Finset (Fin (lagrangeWidth jStar))) :
      8 * (entryStream (pathEntryPlan stage.trace p.1 ν m') 0).length ≤ ws.generator.streamWords :=
    canonical_selector_stream_fits stage.trace p.1 ν m' hjPos hj.le
      ((canonical_selector_summary_slot_le hJ).trans hb.selector.room.summary)
  have hOrdinalRange (k : Fin (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)))) :
      stageFieldDegree jStar * k.val < 2 ^ lookupDepth :=
    (Nat.mul_lt_mul_of_pos_left (k.isLt.trans_le hCoordEq.le) hCutDegree).trans hOrdinal
  have hShared : (fun a : shared => record a) = p.2 := shared_completion_record_shared letter shared p.2
  have hCutDegreeFit : Fits W (stageFieldDegree jStar) := by
    have hCutField := Nat.mul_le_mul_left 4 (Nat.succ_le_succ hj.le)
    exact (hCutField.trans (show stageFieldDegree j ≤ W from hStageTop ▸ hDegree.le)).trans_lt Nat.lt_two_pow_self
  have hCall := leaf_terminal_coordinate_call stage.trace_valid stage.trace_matches
    (canonical_leaf_summary_layout tower trunc hStar u hj) u.task u.arity_le u.diamond κ u.queryCoord q letter p record
    hShared provider hProviderRecord ws words x.mem hProvider hWorkspace rfl hStar hWidth hDegree hLevels
    hb.width_pos hb.selector.scratch hCutDegreeFit
    hLookup hCutWidth hMax.1 hMax.2 hOrdinalRange (canonical_selector_stack_words_eq jStar (j - jStar)).ge
    hStream (entry_decoded_path_words_fit _ (stage.trace.label p.1).val hWidth.le hDegree.le)
    hPath hPathEnd hMod hQueryReady hQuery hGeometry hGeometryLen
  have hPairEnd := hWorkspace.pairs_le_oracle.trans (hWorkspace.oracle_le_scratchEnd.trans hWorkspace.bound)
  have hSumEnd := hWorkspace.pairsStart.trans hPairEnd
  have hNo : DisjointWords ws.pairs ws.scratchWords ws.summaries (truncationBlocks j jStar) :=
    Or.inr hWorkspace.pairsStart
  obtain ⟨y, hy, hyFold, hyPrep, hySummaries, hyValid, hyComp, hyMem⟩ :=
    canonical_leaf_terminal_summaries_execBounded (W := W) (L := L) banks native hNative hNativeFold hNativeWork
      hNativeComp regs provider tower trunc hStar u hj q κ p ready hCall haFrame.fold haFrame.prepared
      hb.width_pos le_rfl hComponent hTable (by change H + 2 * span ≤ H + 8 * span; omega)
      (by change H + 2 * span ≤ H + 9 * span; omega) hSummaryLen (hb.selector.scratch.of_le hSumEnd)
      hSumEnd hNo haBase haCount (haCoord.trans hCoordEq.symm) haDegree haReady
  have hRetained (a' : ℕ) (ha' : a' < ws.readonlyEnd) : y.mem a' = x.mem a' :=
    (hyMem a' (.inl (ha'.trans_le hWorkspace.summaryStart)) (.inl (ha'.trans_le hWorkspace.readonly_le_pairs))).trans
      (haMem a' ha')
  refine ⟨y, (ha.seq hy).mono ?_, ⟨hyFold, hyComp.trans haFrame.component, hyValid.trans haFrame.valid, hyPrep⟩,
    hySummaries, hDesc.frame_slice hComponent ?_, hScalar.frame_slice hScalarRoom ?_, hRetained⟩
  · change 14 + (leafTerminalSummaryLocalTime j jStar + 40) +
        summaryWordsTime (truncationBlocks j jStar)
          (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)))
          (finalTerminalCoordinatePrepareTime j jStar lookupDepth +
            finalTerminalPackedEvaluateTime j jStar N (10 + nativeCost) + 4) ≤ _
    unfold canonicalLeafSummaryTime summaryWordsTime finalTerminalCoordinatePrepareTime
    dsimp only
    gcongr
  · intro a' _ ha'
    exact hRetained a' (ha'.trans_le (show H + span ≤ ws.readonlyEnd by
      change H + span ≤ H + 3 * span
      omega))
  · intro a' _ ha'
    exact hRetained a' ha'

end DesignPIR.Lib.TreeServers
