import DesignPIR.Lib.RTreeTime.OnlineAdmission
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedFor

/-! Occupied online preparation under the concrete common-storage admission bounds.
The execution uses the selector's concrete operands and the terminal summary width. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter Finset RamKit Summaries SummariesAlt Tables
  TreeBuild TreeClient TreeMain TreeServers TwoServers

set_option autoImplicit false

open private leaf_packed_query_of_input from DesignPIR.Lib.TreeServers.CanonicalLeafTerminalSummaries

open private canonicalLeafWeightStageBanks canonical_leaf_weight_sweep_bank_injective
  canonical_leaf_weight_gather_bank_injective canonical_leaf_weight_stages_separate
  canonicalLeafWeightKeep canonical_leaf_weight_keep_outside canonical_leaf_weight_keep_summary
  prep_component_moduli_le_workspace leaf_weight_row_length from DesignPIR.Lib.TreeServers.CanonicalLeafWeights

set_option maxHeartbeats 3500000 in
open Classical in
private theorem online_leaf_summaries_execBounded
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
    (hb : CanonicalSelectorLeafBounds mode n t jStar W b) (hW : 0 < W) :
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
  have hMax := hb.parent_words d le_rfl
  change m < W ∧ m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W at hMax
  have hCutWidth : lagrangeWidth jStar ≤ W := by
    apply Nat.le_trans _ hWidthJ.le
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hj.le)) _
  have hMaskFits : Fits W (recordPositionMask shared) := by
    rw [← finset_position_mask_eq_record_position_mask]
    exact (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hWidthJ.le)
  have hComponent := hb.room.component d hLevel.le H
  have hTable := hb.room.moduli
  have hScalarRoom := (Nat.mul_le_mul_right (truncationBlocks J jStar) hLevel.le).trans hb.room.scalars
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
      hx letter shared p.2 hMask hPacked' hStage hSpan hW hb.scratch hPower hSquare hCoordFits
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
      tower trunc hStar u hj hu κ p hn ht hTree hb le_rfl hSlotVal hzPrepared hx.valid hzDesc hzScalar
    intro z' mask hmask rec hz' hmask' hrec'
    apply hzExact z' mask hmask rec hz' hmask'
    refine hrec'.trans ?_
    simp only [record_code_val, letter, Equiv.trans_apply, finCongr_apply, Fin.val_cast, alphabet_bits_eq]
    rfl
  have hProvider := leaf_packed_oracle_exact_provider (queryBase := 3) (W := W) (L := L) (cost := nativeCost)
    u.task u.arity_le u.diamond κ u.queryCoord letter (fun a => a < ws.readonlyEnd) x.mem hProviderBase hExact
  have hProviderRecord := leaf_packed_oracle_record_preserved jStar (d + 1) d
  obtain ⟨hQuery, hQueryEnd⟩ := leaf_packed_query_of_input hMode q payload banks.fold hx.fold.input_frame hW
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
      ((canonical_selector_summary_slot_le hJ).trans hb.room.summary)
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
    hW hb.scratch hCutDegreeFit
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
      hW le_rfl hComponent hTable (by change H + 2 * span ≤ H + 8 * span; omega)
      (by change H + 2 * span ≤ H + 9 * span; omega) hSummaryLen (hb.scratch.of_le hSumEnd)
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

set_option maxHeartbeats 3500000 in
open Classical in
/-- Load the ordered decoding digits, evaluate each stage row in the current
RAM state, and retain the coefficient and packed summaries. -/
private theorem online_leaf_weight_execBounded
    {n t jStar W j : ℕ} {mode : ServerSetupMode} {b : Fin (t + 1)}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (q : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (payload : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hb : CanonicalSelectorLeafBounds mode n t jStar W b) (hW : 0 < W) :
    let J := firstTreeStage n
    let depth := Nat.clog 2 (t + 1)
    let level := serverLeafLevel t b
    let count := level + 1
    let hLevel := (server_leaf_level_lt_clog ht b).le
    let H := answerLeafScratchBase mode W n jStar level
    let span := n / answerScratchSliceCount depth
    let L := H + n
    let cfg := configuration tower trunc hStar
    let banks := canonicalLeafPreparationBanks depth
    let summary := canonicalLeafSummaryBank depth level hLevel
    let summaryBase := H + 8 * span
    let time := canonicalLeafWeightRowTime n jStar level
    (∀ k < count, MessageDimensionsFit W J jStar k) →
    Fits W (2 ^ (J + 1)) → 8 * count ≤ span →
    (∀ k < count, maskLength (targetLength J jStar k)
      (selectorDegree jStar k * lagrangeQueryCap (J - k * jStar)) ≤ span / count) →
    ∀ {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)}
      {origin x : Data (canonicalLeafCallbackRegisters depth)},
    onlineLeafSlot i.divNat = (u.leafLayout cfg hj).componentCoord (κ, p) →
    LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode)
      (input := n :: b.val :: (pack W q ++ payload)) (value := value) banks trunc hStar i origin x →
    PrepComponentResult H J jStar count i.divNat.val trunc hStar
      (origin.comap (leafPreparationDecoderBank banks)) (x.comap (leafPreparationDecoderBank banks)) →
    CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := level) tower trunc hStar H i.divNat.val x.mem →
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span i.divNat.val x.mem →
    LeafTerminalSummariesAt u cfg hj q κ p (summary 0) (summary 1) summaryBase x →
    ∃ y, ExecBounded W L (canonicalLeafWeightCode mode depth jStar level hLevel) x y
        (canonicalLeafWeightInitTime J jStar level +
          canonicalDecodingWeightPreparationCost level (3 * count + time)) ∧
      LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode)
        (input := n :: b.val :: (pack W q ++ payload)) (value := value) banks trunc hStar i origin y ∧
      LeafTerminalSummariesAt u cfg hj q κ p (summary 0) (summary 1) summaryBase y ∧
      (let (o, s) := (u.leafLayout cfg hj).answerCoord.symm i.modNat;
        y.regs (canonicalLeafWeightReg mode depth) = (u.task.decodingCoefficient u.arity_le u.diamond o κ
          (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p) s.val).val) := by
  intro J depth level count hLevel H span L cfg banks summary summaryBase time hSizes hRoot hRoom hRows
    i origin x hSlot hx hNormalized hDesc hScalars hSummary
  let loop := canonicalLeafWeightSweepBank depth
  let gather := canonicalLeafWeightGatherBank depth
  let digits := canonicalLeafWeightDigitReg depth
  let result := canonicalLeafWeightReg mode depth
  let keep := canonicalLeafWeightKeep depth
  let stageBanks := canonicalLeafWeightStageBanks depth level hLevel
  let decoder := leafPreparationDecoderBank banks
  let header := leafPreparationHeaderBank banks
  let words := canonicalSelectorHeaderWords J jStar H span H (H + span)
  let left := H + 5 * span
  let frontier := H + 6 * span
  let budget := span / count
  let limit := H + 7 * span
  have hLevelLt : level < depth := server_leaf_level_lt_clog ht b
  have hStage : count * jStar ≤ J :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hLevelLt)).trans hTree.le
  have hScratchRoom : 16 * span ≤ n :=
    (Nat.mul_le_mul_right _ (show 16 ≤ answerScratchSliceCount depth by unfold answerScratchSliceCount; omega)).trans
      (answer_scratch_slices_words_le n (answerScratchSliceCount depth))
  have hLimit : limit ≤ L := by dsimp only [limit, L]; omega
  have hFrontier : frontier ≤ L := by dsimp only [frontier, L]; omega
  have hSummaryBelow : summaryBase ≤ L := by dsimp only [summaryBase, L]; omega
  have hSpace : frontier + count * budget ≤ limit := by
    have hDiv : count * budget ≤ span := by simp only [budget, Nat.mul_comm count]; exact Nat.div_mul_le_self ..
    dsimp only [frontier, limit]
    omega
  have hWork : prepComponentWorkspaceEnd H J jStar count ≤ H + span :=
    hb.room.component level hLevel H
  have hMod : J + 1 ≤ span := hb.room.moduli
  have hScalarRoom : level * truncationBlocks J jStar ≤ span :=
    (Nat.mul_le_mul_right _ hLevel).trans hb.room.scalars
  have hArch : H + 5 * span ≤ summaryBase := by dsimp only [summaryBase]; omega
  have hSlotVal : i.divNat.val = (u.childComponentCoord cfg hj (κ, p)).val := congrArg Fin.val hSlot
  let ans := (u.leafLayout cfg hj).answerCoord.symm i.modNat
  let o := ans.1
  let s := ans.2
  have hAnsVal : (u.answerCoord (o, s)).val = i.modNat.val :=
    congrArg Fin.val ((u.leafLayout cfg hj).answerCoord.apply_symm_apply i.modNat)
  obtain ⟨picks, hAncestry, hPairs, hOrdinals, hWeights, hPrefix⟩ :=
    canonical_decoding_weight_stage_picks_with_prefix hu hj o κ p s
  let entries (k : Fin count) := (picks k).entry
  have hDigits (k : Fin count) :
      (cfg.pairCoord (entries k).cutoff (entries k).task.letterCoord (entries k).pair).val =
        componentPairDigit J jStar count i.divNat.val k := by
    rw [hSlotVal]
    exact hPairs k
  have hOrd (k : Fin count) : (picks k).ordinal.val = answerMonomialDigit J jStar count i.modNat.val k := by
    rw [← hAnsVal]
    exact hOrdinals k
  obtain ⟨a, ha, haFrame, haSummary, haInit⟩ := canonical_leaf_weight_init_preserving_execBounded
    hj hLevel κ p q hx hSummary hW hStage hSizes hRoot hRoom
    (hb.scratch.of_le hFrontier) hFrontier (Nat.le_add_right ..) hWork hMod hArch
  have haLow (addr : ℕ) (haddr : addr < H + 3 * span) : a.mem addr = x.mem addr :=
    haInit.mem_before (by omega)
  have haValid : a.regs (decoder 94) = x.regs (decoder 94) := haFrame.valid.trans hx.valid.symm
  have haNorm : PrepComponentResult H J jStar count i.divNat.val trunc hStar
      (origin.comap decoder) (a.comap decoder) :=
    hNormalized.frame_below_workspace haFrame.prepared.ancestors.layout haValid
      (fun addr haddr => haLow addr (haddr.trans_le (hWork.trans (by omega))))
  have haDesc := hDesc.frame_slice hWork (fun addr _ haddr => haLow addr (haddr.trans_le (by omega)))
  have haScalars := hScalars.frame_slice hScalarRoom (fun addr _ haddr => haLow addr haddr)
  let ready (k : Fin count) (z : Data (recursiveSelectorRegisters 7 k.val)) :=
    SelectorHeaderReady (recursiveSelectorProviderSlots 7 k.val).global words (H + 3 * span) a.mem z
  have hProviders (k : Fin count) :
      let e := entries k
      ExactSelectorTableProvider (W := W) (L := L) (cost := canonicalSelectorProviderTime n jStar k.val)
        (base := canonicalSelectorProviderBase H span) (span := canonicalSelectorProviderSpan span k.val)
        e.task.task e.task.arity_le e.task.diamond e.component
        (TreeBuild.maskCoord e.task.targetCoord (selectorDegree jStar k.val) (lagrangeQueryCap e.j))
        e.task.letterCoord (decodingWeightProviderRegs k.val) (canonicalSelectorTableCode jStar count k.val) (ready k) := by
    dsimp only
    let e := entries k
    have hk : k.val ≤ level := Nat.le_of_lt_succ k.isLt
    have hkPrefix : RetainedSelectorDigits e.task e.component level i.divNat.val hk := by
      rw [hSlotVal]
      exact hPrefix k
    intro z mask hmask record hz hzMask hzRecord
    let reference : Data (canonicalLeafCallbackRegisters depth) := ⟨a.regs, z.mem⟩
    have hMemory (addr : ℕ) (haddr : addr < H + 2 * span) : reference.mem addr = a.mem addr :=
      hz.memory_eq addr (haddr.trans_le (by omega))
    have hPrepared := haFrame.prepared.frame_slices (y := reference) hWork hMod (fun _ => rfl) (fun _ => rfl) hMemory
    have hDescs := haDesc.frame_slice hWork (fun addr _ haddr => hMemory addr (haddr.trans_le (by omega)))
    have hScalars := haScalars.frame_slice hScalarRoom (fun addr _ haddr => hz.memory_eq addr haddr)
    have hExact := (canonical_selector_provider_of_retained_digits (b := b) (L := L) tower trunc hStar e.task
      (hAncestry k) e.component hk hn ht hTree hb le_rfl hkPrefix hPrepared haFrame.valid hDescs hScalars).mask_coord
    obtain ⟨y, hy, hPost, hMem, hFit, hBound, hBits, hBase⟩ :=
      hExact z mask hmask record ⟨hz.registers, fun _ _ => rfl⟩ hzMask hzRecord
    exact ⟨y, hy, ⟨hPost.registers, fun addr haddr =>
      (hPost.memory_eq addr (haddr.trans_le (show H + 3 * span ≤ canonicalSelectorProviderBase H span by
        unfold canonicalSelectorProviderBase
        omega))).trans
        (hz.memory_eq addr haddr)⟩, hMem, hFit, hBound, hBits, hBase⟩
  have hHeaderAt (k : Fin 7) : a.regs (header k) = words k := by
    fin_cases k
    · exact haFrame.prepared.header.initialStage
    · exact (haFrame.prepared.modulus haFrame.valid).1
    · exact haFrame.prepared.header.degree
    · exact haFrame.prepared.header.scratchBase
    · exact haFrame.prepared.header.sliceWidth
    · exact haFrame.prepared.header.componentBase
    · exact haFrame.prepared.header.stageModuliBase
  have hReady (k : Fin count) (z : Data (canonicalLeafCallbackRegisters depth))
      (hMem : ∀ addr < left, z.mem addr = a.mem addr)
      (hReg : ∀ l, z.regs ((stageBanks k).provider ((recursiveSelectorProviderSlots 7 k.val).global l)) =
        a.regs (header l)) : ready k (z.comap (stageBanks k).provider) :=
    ⟨fun l => (hReg l).trans (hHeaderAt l), fun addr hd => hMem addr (hd.trans_le (by dsimp only [left]; omega))⟩
  have hCount : Fits W count := hb.scratch.of_le (by change count ≤ H + n; omega)
  have hLeft : left ≤ L := by dsimp only [left, L]; omega
  have hLeftScratch : left ≤ limit := by dsimp only [left, limit]; omega
  have hWidth (k : Fin count) : lagrangeWidth (entries k).j < W := by
    have hjTop := (entries k).task.stage_eq.trans_le (Nat.sub_le ..)
    exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hjTop)) _).trans_lt hb.initial_width
  have hWidthSpan (k : Fin count) : 2 * lagrangeWidth (entries k).j ≤ span := by
    have hjTop := (entries k).task.stage_eq.trans_le (Nat.sub_le ..)
    have hMono : lagrangeWidth (entries k).j ≤ lagrangeWidth J :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hjTop)) _
    have hCompletion : 4 * lagrangeWidth J ≤ span := hb.room.completion
    omega
  have hSummaryEnd : summaryBase + truncationBlocks j jStar ≤ canonicalSelectorProviderBase H span := by
    have hBlock : truncationBlocks j jStar ≤ lagrangeWidth J := by
      have hjTop : j ≤ J := u.stage_eq.trans_le (Nat.sub_le ..)
      unfold truncationBlocks lagrangeWidth
      rw [pow_succ]
      have hPow : 2 ^ (j - jStar) ≤ 2 ^ J :=
        Nat.pow_le_pow_right two_pos ((Nat.sub_le j jStar).trans hjTop)
      have hp := Nat.two_pow_pos J
      omega
    have hCompletion : 4 * lagrangeWidth J ≤ span := hb.room.completion
    dsimp only [summaryBase, canonicalSelectorProviderBase]
    omega
  have hModEnd : prepComponentModuliBase H J jStar count ≤ H + span :=
    prep_component_moduli_le_workspace.trans hWork
  have hPre (k : Fin count) : decodingWeightStagePreorderAddress (prepComponentPathBase H count)
      (prepComponentPathStride J jStar) k.val < left := by
    have hP := (canonical_prep_path_ends_before_moduli (H := H) k
      ((entries k).task.stage_eq.trans_le (Nat.sub_le ..)) (entries k).cutoff.le).1
    change prepComponentPathBase H count + k.val * prepComponentPathStride J jStar + 5 < left
    change prepComponentPathBase H count + k.val * prepComponentPathStride J jStar + 1 +
      nodeWorkspaceWords jStar ((entries k).j - jStar) ≤ _ at hP
    have hSpan : 0 < span := by omega
    dsimp only [left]
    have := hP.trans hModEnd
    omega
  have hDescriptor (k : Fin count) : prepComponentDescriptorBase H count + 6 * k.val + 3 < left := by
    have hIdx := Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt k.isLt)
    rw [Nat.mul_succ] at hIdx
    have hPath : prepComponentPathBase H count ≤ prepComponentModuliBase H J jStar count := Nat.le_add_right ..
    have := hPath.trans hModEnd
    unfold prepComponentPathBase prepComponentDescriptorBase at *
    dsimp only [left]
    omega
  have hBanks (k : Fin count) := canonical_leaf_weight_stages_separate hLevel k
  have hLoopKeep (k : Fin 11) : ¬keep (loop k) :=
    canonical_leaf_weight_keep_outside (show 231 ≤ 483 + k.val by omega)
      (show 483 + k.val ≠ 460 + 19 by omega) (.inl (show 483 + k.val < 552 by omega))
  have hGatherKeep (k : Fin 7) : ¬keep (gather k) :=
    canonical_leaf_weight_keep_outside (show 231 ≤ 494 + k.val by omega)
      (show 494 + k.val ≠ 460 + 19 by omega) (.inl (show 494 + k.val < 552 by omega))
  have hResultKeep : ¬keep result := by
    have hr : result.val = 395 ∨ result.val = 330 := by
      cases mode
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl rfl
    exact canonical_leaf_weight_keep_outside (by omega) (by omega) (.inl (by omega))
  have hWorkKeep (k : Fin count) (l : Fin 44) : ¬keep ((stageBanks k).work l) :=
    canonical_leaf_weight_keep_outside (show 231 ≤ 501 + l.val by omega)
      (show 501 + l.val ≠ 460 + 19 by omega) (.inl (show 501 + l.val < 552 by omega))
  have hCopyKeep (k : Fin count) (l : Fin 7) : ¬keep ((stageBanks k).copy l) :=
    canonical_leaf_weight_keep_outside (show 231 ≤ 545 + l.val by omega)
      (show 545 + l.val ≠ 460 + 19 by omega) (.inl (show 545 + l.val < 552 by omega))
  have hProviderKeep (k : Fin count) (l : Fin (recursiveSelectorRegisters 7 k.val)) :
      ¬keep ((stageBanks k).provider l) := by
    apply canonical_leaf_weight_keep_outside
    · change 231 ≤ 552 + (leafPackedOracleRegisters depth + 180) + l.val
      omega
    · change 552 + (leafPackedOracleRegisters depth + 180) + l.val ≠ 460 + 19
      omega
    · exact Or.inr (Nat.le_add_right ..)
  have hParent (k : Fin count) :
      (depirLevelBounds J jStar k.val).alphabetLog < W ∧
        (depirLevelBounds J jStar k.val).alphabetLog * lagrangeWidth (entries k).j ≤ W := by
    rw [alphabet_bits_eq, (entries k).task.stage_eq]
    have hk := hb.parent_words k.val (Nat.le_of_lt_succ k.isLt)
    exact ⟨hk.1, (Nat.mul_le_mul_left _ (le_max_right ..)).trans hk.2⟩
  have hRowBudget (k : Fin count) : (entries k).rowLength ≤ budget := by
    change maskLength (targetLength J jStar k.val) (selectorDegree jStar k.val * lagrangeQueryCap (entries k).j) ≤ budget
    rw [(entries k).task.stage_eq]
    exact hRows k k.isLt
  have hTime (k : Fin count) : decodingWeightStageSetupTime J jStar k.val (lagrangeWidth (entries k).j) +
      (8 + (canonicalSelectorProviderTime n jStar k.val + (7 * (entries k).rowLength + 10))) ≤ time := by
    rw [leaf_weight_row_length, (entries k).task.stage_eq]
    exact decoding_weight_stage_time_le_leaf (Nat.le_of_lt_succ k.isLt)
  have hCallback := canonical_decoding_weight_stages_of_providers
    (W := W) (L := L) (left := left) (initialFrontier := frontier) (rowBudget := budget)
    (summaryBase := summaryBase) (summaryWords := truncationBlocks j jStar)
    tower trunc hStar entries decoder header loop (canonical_leaf_weight_sweep_bank_injective _)
    stageBanks hBanks (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    keep hLoopKeep (fun k => .inl (show 65 + k.val < 231 by omega))
    (fun k => .inl (show 65 + (144 + k.val) < 231 by omega))
    hWorkKeep hCopyKeep hProviderKeep haNorm haFrame.prepared.header haFrame.valid hDigits
    ready (fun k => canonicalSelectorProviderTime n jStar k.val) hProviders hReady
    hW hb.scratch hCount hLeft hLeftScratch hSpace hSummaryEnd hSummaryBelow hPre hDescriptor
    (fun k hk => (hb.dimensions k (Nat.le_of_lt_succ hk)).caps)
    (fun k hk => (hb.dimensions k (Nat.le_of_lt_succ hk)).query)
    (fun k => hb.scratch.of_le (by
      have hCount : k.val ≤ count := k.isLt.le
      change max 7 k.val ≤ H + n
      omega))
    (fun k => by have := hWidthSpan k; dsimp only [summaryBase]; omega)
    (fun k => (hWidth k).le) (fun k => Nat.pow_lt_pow_right (by decide) (hParent k).1)
    (fun k => (hParent k).2) hRowBudget hTime
  obtain ⟨y, hy, hyFrame, hySummary, hyWeight⟩ := leaf_weight_preserving_summaries_execBounded
    hu hj κ p q banks haFrame (summary 0) (summary 1) haSummary loop gather digits result
    (canonical_leaf_weight_sweep_bank_injective _) (canonical_leaf_weight_gather_bank_injective _) _
    keep hLoopKeep hGatherKeep hResultKeep (fun k => .inl (show 0 + k.val < 231 by omega))
    (.inr (.inl rfl)) (fun k => .inl (show 65 + k.val < 231 by omega)) (.inl (show 64 < 231 by decide))
    (canonical_leaf_weight_keep_summary hLevel 0) (canonical_leaf_weight_keep_summary hLevel 1)
    (fun k => (picks k).ordinal) (fun k => (entries k).coefficients) hOrd haInit.digits hCallback
    hW haInit.count haInit.one haInit.base haInit.frontier haInit.digitBase
    haInit.digits_below_base haInit.rows_below_frontier hSpace (hb.scratch.of_le hLimit) hLimit
    (Nat.le_add_right ..) (by dsimp only [left]; omega) (by dsimp only [limit, summaryBase]; omega)
    hWork hMod hWeights
  exact ⟨y, ha.seq hy, hyFrame, hySummary, hyWeight⟩

/-- Existing selector arithmetic already bounds the mixed-radix dimensions. -/
private theorem online_leaf_weight_bounds_of_room {mode n t jStar W b}
    (h : CanonicalSelectorLeafBounds mode n t jStar W b)
    (hDigits : 8 * (serverLeafLevel t b + 1) ≤ n / answerScratchSliceCount (Nat.clog 2 (t + 1)))
    (hRows : ∀ i < serverLeafLevel t b + 1,
      targetLength (firstTreeStage n) jStar (i + 1) ≤
        (n / answerScratchSliceCount (Nat.clog 2 (t + 1))) / (serverLeafLevel t b + 1)) :
    CanonicalLeafWeightBounds mode n t jStar W b := by
  let J := firstTreeStage n
  have hRoot : 2 ^ (J + 1) ≤ 4 * lagrangeWidth J := by
    have hTwo : 2 ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 1 J)
    unfold lagrangeWidth
    omega
  have hRootFit : Fits W (2 ^ (J + 1)) := h.scratch.of_le
    (hRoot.trans (h.room.completion.trans ((Nat.div_le_self n _).trans (Nat.le_add_left ..))))
  refine ⟨?_, hRootFit, hDigits, hRows⟩
  intro i hi
  have hFit := h.dimensions i (Nat.lt_succ_iff.mp hi)
  exact ⟨hFit.caps, hFit.query, hFit.answer, hFit.output⟩

/-- One subdivision by the maximum leaf count works uniformly for all rows
retained by any leaf. The level-dependent row bound gives the extra room. -/
private theorem eventually_online_leaf_weight_bounds (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (_hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
        (mode : ServerSetupMode) (W : ℕ) (b : Fin (t + 1)),
        CanonicalSelectorLeafBounds mode n t jStar W b →
        CanonicalLeafWeightBounds mode n t jStar W b := by
  let r := Nat.clog 2 (t + 1)
  let M := answerScratchSliceCount r
  let C := 21 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1)
  have hr : 0 < r := Nat.clog_pos (by decide) (by omega)
  have hM : 0 < M := by unfold M answerScratchSliceCount; omega
  filter_upwards [eventually_answer_scratch_slice_room (Nat.mul_pos hM hr),
    eventually_level_factor_le r C (δ := 1 / 2) (by norm_num),
    eventually_ge_atTop (8 * r * M)] with n hRoom hSize hDigit hJ mode W b h
  let span := n / M
  have hLevel : serverLeafLevel t b < r := server_leaf_level_lt_clog ht b
  have hCount : serverLeafLevel t b + 1 ≤ r := Nat.succ_le_of_lt hLevel
  apply online_leaf_weight_bounds_of_room h
  · change 8 * (serverLeafLevel t b + 1) ≤ n / M
    exact (Nat.mul_le_mul_left 8 hCount).trans ((Nat.le_div_iff_mul_le hM).2 hDigit)
  · intro i hi
    have hir : i < r := hi.trans_le hCount
    have hBudget := selector_product_budget_le_at_depth hcounts hStar hJ hir
    let S : ℝ := targetLength (firstTreeStage n) jStar (i + 1)
    let B : ℝ := 4 * (S + 1) + 1
    have hS₀ : 0 ≤ S := by positivity
    have hB₁ : 1 ≤ B := by unfold B; linarith
    have hSB : S ≤ B := by unfold B; linarith
    have hB₄ : B ≤ B ^ (4 : ℕ) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hB₁ (show 1 ≤ (4 : ℕ) by decide))
    have hCast : (targetLength (firstTreeStage n) jStar (i + 1) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine ((hSB.trans hB₄).trans ?_).trans (hBudget.trans (hSize ⟨i, hir⟩))
      have hPos : 0 ≤ B ^ (4 : ℕ) := by positivity
      linarith
    have hEach : targetLength (firstTreeStage n) jStar (i + 1) ≤ span / r := by
      rw [show span = n / M from rfl, Nat.div_div_eq_div_mul]
      exact hRoom.2 _ hCast
    exact hEach.trans (Nat.div_le_div_left hCount (Nat.succ_pos _))

/-- The selector's scratch and word bounds supply every size-dependent input.
The fixed terminal lookup only needs its depth to fit below the current stage. -/
private theorem online_leaf_terminal_summary_bounds_of_lookup
    {mode : ServerSetupMode} {n t jStar W : ℕ} {b : Fin (t + 1)}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hb : CanonicalSelectorLeafBounds mode n t jStar W b)
    (hSummaryWidth : summaryLength jStar (2 ^ alphabetBits jStar (serverLeafLevel t b)) ≤ W)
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
  have hSpan : 0 < span := Nat.div_pos hb.room.count (by unfold answerScratchSliceCount; omega)
  have hSlot : twoSummarySlotWords j ≤ span :=
    (canonical_selector_summary_slot_le hTop).trans hb.room.summary
  have hSlotFit : Fits W (twoSummarySlotWords J) :=
    hb.scratch.of_le (hb.room.summary.trans ((Nat.div_le_self ..).trans (Nat.le_add_left ..)))
  have hRootLevels := twoSummary_entry_levels_fit hJ hSlotFit hb.field
  have hDegree : stageFieldDegree j < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hTop)).trans_lt hb.field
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
    have hCompletion : 4 * lagrangeWidth J ≤ span := hb.room.completion
    omega
  have hEnd : canonicalSelectorProviderBase H span + canonicalSelectorProviderSpan span level ≤ H + n := by
    have hSlice := canonical_selector_slice_window (base := H) (n := n)
      (Nat.succ_le_of_lt (server_leaf_level_lt_clog ht b)) 0
    simpa [canonicalSelectorSlice, answerProviderSlice, canonicalSelectorProviderBase,
      canonicalSelectorProviderSpan, Nat.add_mul, Nat.add_assoc, span, level] using hSlice
  have hWorkspace := leaf_terminal_summary_workspace_valid hStage
    (hb.room.component level (server_leaf_level_lt_clog ht b).le H) hb.room.moduli hEnd
    ((twoSummary_blocks_le_slot (hStar.trans hj)).trans hSlot) hPairRoom
    ((twoSummary_frames_le_slot (hStar.trans hj) hj).trans hSlot) (by
      change canonicalSelectorStackWords jStar (j - jStar) ≤ span
      rw [canonical_selector_stack_words_eq]
      exact (twoSummary_stack_le_slot (hStar.trans hj) hj).trans hSlot)
  refine ⟨hWorkspace, hPower, hSquare, ?_, ?_, ?_, hLookup, ?_, hSummaryWidth, hSpan⟩
  · change EntryLevelsFit W (jStar + (j - jStar))
    rw [hEq]
    exact hLevels
  · change lagrangeWidth (jStar + (j - jStar)) < W
    rw [hEq]
    exact (hWidth j hTop).trans_lt hb.initial_width
  · change stageFieldDegree (jStar + (j - jStar)) < W
    rw [hEq]
    exact hDegree
  · exact hPower.of_le <| Nat.pow_le_pow_right two_pos
      (hLookup.trans ((Nat.sub_le j jStar).trans (hTop.trans (Nat.le_succ _))))

/-- One threshold accommodates the fixed lookup at every leaf of the tree. -/
private theorem eventually_online_leaf_terminal_summary_bounds {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop, ∀ mode W (b : Fin (t + 1)),
      CanonicalSelectorLeafBounds mode n t jStar W b →
      summaryLength jStar (2 ^ alphabetBits jStar (serverLeafLevel t b)) ≤ W →
      CanonicalLeafTerminalSummaryBounds mode n t jStar W b := by
  let maxDepth := Nat.clog 2 (t + 1)
  let lookupBudget := ∑ b : Fin (t + 1), leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b)
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually
    (eventually_ge_atTop (maxDepth * jStar + lookupBudget))] with n hJ
  intro mode W b hb hSummaryWidth
  apply online_leaf_terminal_summary_bounds_of_lookup ht hStar hb hSummaryWidth
  have hBudget : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤ lookupBudget :=
    single_le_sum (f := fun k : Fin (t + 1) => leafTerminalSummaryLookupDepth jStar (serverLeafLevel t k))
      (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hLevel : (serverLeafLevel t b + 1) * jStar ≤ maxDepth * jStar :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (server_leaf_level_lt_clog ht b))
  rw [Nat.succ_mul] at hLevel
  change maxDepth * jStar + lookupBudget ≤ firstTreeStage n at hJ
  omega

set_option maxHeartbeats 3200000 in
open Classical in
/-- Each occupied component uses the canonical summary words and decoding coefficient. -/
private theorem online_leaf_occupied_execBounded {n t jStar W j : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t)
    (_hcounts : Statements.lem_depir_counts) (hn : 2 ≤ n)
    (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (mode : ServerSetupMode) (hMode : mode ≠ .prep) (b : Fin (t + 1))
    (hb : CanonicalSelectorLeafBounds mode n t jStar W b) (hW : 0 < W)
    (hSummaryBounds : CanonicalLeafTerminalSummaryBounds mode n t jStar W b)
    (hWeightBounds : CanonicalLeafWeightBounds mode n t jStar W b)
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (q : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (payload : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b))) :
    let J := firstTreeStage n
    let depth := Nat.clog 2 (t + 1)
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase mode W n jStar level
    let span := n / answerScratchSliceCount depth
    let summary := canonicalLeafSummaryBank depth level (server_leaf_level_lt_clog ht b).le
    let TS := canonicalLeafSummaryTime j jStar (targetLength J jStar (level + 1))
      (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))) (canonicalSelectorProviderTime n jStar level)
    let TW := canonicalLeafWeightInitTime J jStar level +
      canonicalDecodingWeightPreparationCost level (3 * (level + 1) + canonicalLeafWeightRowTime n jStar level)
    LeafOccupiedPreparation (W := W) (L := H + n) (H := H) (span := span) (base := H + 8 * span)
      (T := sharedDescriptorNormalizeTime (level + 1) +
        ((1 + level * canonicalAncestorScalarStageTime J jStar) + (TS + TW)))
      (canonicalLeafPreparationBanks depth) u tower trunc hStar hj q mode
      (n :: b.val :: (pack W q ++ payload)) value
      (summary 0) (summary 1) (canonicalLeafWeightReg mode depth) (canonicalLeafOccupiedCode ht jStar mode b) := by
  intro J depth level H span summary TS TW i origin x hx hComponent hp hv κ p hSlot
  let cfg := configuration tower trunc hStar
  let banks := canonicalLeafPreparationBanks depth
  let decoder := leafPreparationDecoderBank banks
  let header := leafPreparationHeaderBank banks
  let scalar := canonicalLeafScalarBank depth
  let init := canonicalLeafSummaryInitBank depth
  let look := leafTerminalSummaryLookupDepth jStar level
  let count := level + 1
  let L := H + n
  have hLevel : level < depth := server_leaf_level_lt_clog ht b
  have hStage : count * jStar < J := (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hLevel)).trans_lt hTree
  have hRoom : 16 * span ≤ n :=
    (Nat.mul_le_mul_right _ (show 16 ≤ answerScratchSliceCount depth by unfold answerScratchSliceCount; omega)).trans
      (answer_scratch_slices_words_le n (answerScratchSliceCount depth))
  have hWork : prepComponentWorkspaceEnd H J jStar count ≤ H + span := hb.room.component level hLevel.le H
  have hMod : J + 1 ≤ span := hb.room.moduli
  have hStageTable : prepComponentModuliBase H J jStar count ≤ H + span := by
    apply Nat.le_trans _ hWork
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  have hModBelow : prepComponentModuliBase H J jStar count ≤ L := hStageTable.trans (by dsimp only [L]; omega)
  have hSlotVal : (u.childComponentCoord cfg hj (κ, p)).val = i.divNat.val := (congrArg Fin.val hSlot).symm
  obtain ⟨a, ha, haPrep, haValid, haNorm, haMem, haRegs⟩ :=
    shared_descriptor_normalize_execBounded banks hp hv hb.scratch hModBelow hStageTable
  have haFold := hx.frame_scratch hW (fun k _ => haRegs _ (fun l _ => by
    intro he
    have hh : 65 + l.val = 0 + k.val := congrArg Fin.val he
    omega)) (fun addr haddr => haMem addr (Or.inl (haddr.trans_le (Nat.le_add_right ..))))
  have haComp : a.regs banks.component = i.divNat.val := (haRegs _ (fun l _ => by
    intro he
    have hh : 65 + l.val = 64 := congrArg Fin.val he
    omega)).trans hComponent
  have hScalarSpace := ancestor_scalar_space_of_prefix hW hb.field hb.initial_width.le hStage
    hb.scratch (show H + 4 * span ≤ L by dsimp only [L]; omega) hWork
  have hScalarWork (k : Fin 89) (l : Fin 166) : scalar k ≠ banks.work l := by
    intro he
    have hh : 231 + k.val = 65 + l.val := congrArg Fin.val he
    omega
  have hScalarFold (k : Fin 89) (l : Fin 64) : scalar k ≠ banks.fold l := by
    intro he
    have hh : 231 + k.val = 0 + l.val := congrArg Fin.val he
    omega
  have hScalarComp (k : Fin 89) : scalar k ≠ banks.component := by
    intro he
    have hh : 231 + k.val = 64 := congrArg Fin.val he
    omega
  obtain ⟨c, hc, hcScalars, hcPrep, hcMem, hcRegs⟩ :=
    canonical_ancestor_scalar_sweep_execBounded tower trunc hStar hj hu κ p hSlotVal decoder header scalar
      (banks.fold 5) (canonical_leaf_scalar_bank_injective _) (fun _ k => hScalarWork k _) (fun _ k => hScalarWork k _)
      hScalarSpace (by omega)
      (fun k hk => canonical_ancestor_scalar_stage_time_le
        ((Nat.mul_le_mul_right _ (show k + 1 ≤ count by omega)).trans hStage.le)) haPrep haValid
  have hcLow (addr : ℕ) (haddr : addr < H + 2 * span) : c.mem addr = a.mem addr :=
    hcMem addr (.inl haddr) (.inl (haddr.trans_le (by omega)))
  have hcValid : c.regs (leafPreparationValidityReg banks) = a.regs (leafPreparationValidityReg banks) :=
    hcRegs _ (fun k => hScalarWork k _)
  have hcFrame : LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode)
      (input := n :: b.val :: (pack W q ++ payload)) (value := value) banks trunc hStar i origin c :=
    ⟨haFold.frame_scratch hW (fun k _ => hcRegs _ (fun l => hScalarFold l k))
      (fun addr haddr => hcLow addr (haddr.trans_le (Nat.le_add_right ..))),
      (hcRegs _ hScalarComp).trans haComp, hcValid.trans haValid, hcPrep⟩
  have hcNorm := haNorm.frame_below_workspace hcPrep.ancestors.layout hcValid
    (fun addr haddr => hcLow addr (haddr.trans_le (hWork.trans (by omega))))
  have hcDesc := CanonicalSelectorDescriptorRowsAt.of_component (n := n) tower trunc hStar hcNorm hcFrame.valid
  have hInitSeparate (k : Fin 64) (l : Fin (leafPackedOracleRegisters level + 180)) : init k ≠ summary l := by
    intro he
    have hh : 396 + k.val = 552 + l.val := congrArg Fin.val he
    omega
  have hInitFold (k l : Fin 64) : init k ≠ banks.fold l := by
    intro he
    have hh : 396 + k.val = 0 + l.val := congrArg Fin.val he
    omega
  have hInitWork (k : Fin 64) (l : Fin 166) : init k ≠ banks.work l := by
    intro he
    have hh : 396 + k.val = 65 + l.val := congrArg Fin.val he
    omega
  have hInitComp (k : Fin 64) : init k ≠ banks.component := by
    intro he
    have hh : 396 + k.val = 64 := congrArg Fin.val he
    omega
  have hSummaryFold (k : Fin (leafPackedOracleRegisters level + 180)) (l : Fin 64) : summary k ≠ banks.fold l := by
    intro he
    have hh : 552 + k.val = 0 + l.val := congrArg Fin.val he
    omega
  have hSummaryWork (k : Fin (leafPackedOracleRegisters level + 180)) (l : Fin 166) : summary k ≠ banks.work l := by
    intro he
    have hh : 552 + k.val = 65 + l.val := congrArg Fin.val he
    omega
  have hSummaryComp (k : Fin (leafPackedOracleRegisters level + 180)) : summary k ≠ banks.component := by
    intro he
    have hh : 552 + k.val = 64 := congrArg Fin.val he
    omega
  have hJ := u.stage_eq
  have hLookup : look ≤ j - jStar := hJ.symm ▸ hSummaryBounds.lookup_le
  have hLevels : EntryLevelsFit W (jStar + (j - jStar)) := hJ.symm ▸ hSummaryBounds.levels
  have hWidth : lagrangeWidth (jStar + (j - jStar)) < W := hJ.symm ▸ hSummaryBounds.width
  have hDegree : stageFieldDegree (jStar + (j - jStar)) < W := hJ.symm ▸ hSummaryBounds.degree
  have hSpace : (leafTerminalSummaryWorkspace H J jStar level span).Valid j jStar
      (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L :=
    hJ.symm ▸ hSummaryBounds.workspace
  have hOrdinal : stageFieldDegree jStar * leafTerminalCoordinateCount jStar (alphabetBits jStar level) < 2 ^ look := by
    unfold look leafTerminalSummaryLookupDepth
    exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨d, hd, hdFrame, hdSummary, hdDesc, hdScalars, hdMem⟩ :=
    online_leaf_summaries_execBounded hMode tower trunc hStar u hj hu κ p q payload value banks init summary
      (canonical_leaf_summary_init_bank_injective _) (canonical_leaf_summary_bank_injective _ _ _)
      hInitSeparate hInitFold hInitWork hInitComp hSummaryFold hSummaryWork hSummaryComp hn ht hTree hb hW
      hSpace hSummaryBounds.span_pos hSummaryBounds.power hSummaryBounds.square hLevels hWidth hDegree
      hSummaryBounds.lookup_fit hLookup hOrdinal hSummaryBounds.summary_width hSlot hcFrame hcDesc hcScalars
  have hdNorm := hcNorm.frame_below_workspace hdFrame.prepared.ancestors.layout (hdFrame.valid.trans hcFrame.valid.symm)
    (fun addr haddr => hdMem addr (haddr.trans_le (hWork.trans (show H + span ≤ H + 3 * span by omega))))
  obtain ⟨y, hy, hyFrame, hySummary, hyWeight⟩ :=
    online_leaf_weight_execBounded tower trunc hStar u hj hu κ p q payload value hn ht hTree hb hW
      hWeightBounds.dimensions hWeightBounds.root hWeightBounds.digits_room hWeightBounds.row_room
      hSlot hdFrame hdNorm hdDesc hdScalars hdSummary
  exact ⟨y, ha.seq (hc.seq (hd.seq hy)), hyFrame.fold, hyFrame.component, hyFrame.valid, hyFrame.prepared,
    hySummary, hyWeight⟩

/-- Uniform occupied preparation at every common-storage word width. -/
def OnlineLeafOccupiedFor {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t) : Prop :=
  let depth := Nat.clog 2 (t + 1)
  let cfg := configuration tower trunc hStar
  ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ (_hn : 2 ≤ n) (_hJ : depth * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (W dlen B : ℕ),
    OnlineAdmissionBounds n t jStar W dlen B b →
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase .online W n jStar level
    let span := n / answerScratchSliceCount depth
    let summary := canonicalLeafSummaryBank depth level (server_leaf_level_lt_clog ht b).le
    ∀ j (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j),
      CanonicalTaskAncestry cfg u →
      ∀ (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
        (payload : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level)),
        ∃ T : ℕ, (T : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * level + 3)) ∧
          LeafOccupiedPreparation (W := W) (L := H + n) (H := H) (span := span) (base := H + 8 * span)
            (canonicalLeafPreparationBanks depth) u tower trunc hStar hj query .online
            (n :: b.val :: (pack W query ++ payload)) value
            (summary 0) (summary 1) (canonicalLeafWeightReg .online depth) (canonicalLeafOccupiedCode ht jStar .online b) (T := T)

set_option maxHeartbeats 1200000 in
open Classical in
/-- Take one threshold for the finite leaf family and charge all occupied calls
to their fixed leaf exponent. -/
theorem online_leaf_occupied_for {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t)
    (hcounts : Statements.lem_depir_counts) :
    OnlineLeafOccupiedFor tower trunc hStar ht := by
  let depth := Nat.clog 2 (t + 1)
  let Csummary := canonicalLeafSummaryTimeCoefficient jStar depth (canonicalSelectorTimeCoefficient jStar depth)
  let Cweight := canonicalLeafWeightTimeCoefficient jStar depth
  let C := max (canonicalLeafScalarTimeCoefficient jStar depth : ℝ) (max Csummary Cweight) + 3
  obtain ⟨nSummary, hSummary⟩ := eventually_atTop.mp (eventually_online_leaf_terminal_summary_bounds ht hStar)
  obtain ⟨nWeight, hWeight⟩ := eventually_atTop.mp (eventually_online_leaf_weight_bounds hcounts ht hStar)
  refine ⟨C, max nSummary nWeight, ?_⟩
  intro n hn₀ hn hJ b W dlen B hb
  let level := serverLeafLevel t b
  have hLevel : level < depth := server_leaf_level_lt_clog ht b
  have hSummaryBounds := hSummary n ((le_max_left ..).trans hn₀) .online W b hb.selector hb.summary_width
  have hWeightBounds := hWeight n ((le_max_right ..).trans hn₀) hJ .online W b hb.selector
  dsimp only
  intro j u hj hu query payload value
  let J := firstTreeStage n
  let N := targetLength J jStar (level + 1)
  let coords := Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))
  let TS := canonicalLeafSummaryTime j jStar N coords (canonicalSelectorProviderTime n jStar level)
  let TW := canonicalLeafWeightInitTime J jStar level +
    canonicalDecodingWeightPreparationCost level (3 * (level + 1) + canonicalLeafWeightRowTime n jStar level)
  have hJpos : 1 ≤ J := by omega
  have hTS : (TS : ℝ) ≤ (2 : ℝ) ^ (Csummary * (J : ℝ) ^ (2 * level + 3)) :=
    canonical_leaf_summary_time_le hcounts hStar hJ hLevel u hj.le (hb.selector.cost level le_rfl)
  have hTW : (TW : ℝ) ≤ (2 : ℝ) ^ (Cweight * (J : ℝ) ^ (2 * level + 3)) :=
    canonical_leaf_weight_time_le hcounts hStar hJ hLevel
  refine ⟨_, canonical_leaf_occupied_time_le (jStar := jStar) hJpos hLevel.le hTS hTW, ?_⟩
  exact online_leaf_occupied_execBounded tower trunc hStar ht hcounts hn hJ .online
    (by intro h; cases h) b hb.selector hb.width_pos hSummaryBounds hWeightBounds u hj hu query payload value

end DesignPIR.Lib.RTreeTime
