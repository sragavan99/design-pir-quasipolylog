import DesignPIR.Lib.TreeServers.CanonicalSelectorAncestry
import DesignPIR.Lib.TreeServers.CanonicalLeafWeightInit
import DesignPIR.Lib.TreeServers.CanonicalDecodingWeightStages
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-! Evaluate the decoding coefficient from the retained ancestor layouts. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain TwoServers

set_option autoImplicit false

private def canonicalLeafWeightStageBanks (depth level : ℕ) (hLevel : level ≤ depth)
    (i : Fin (level + 1)) : DecodingWeightStageBanks (canonicalLeafCallbackRegisters depth) i.val where
  decoder := leafPreparationDecoderBank (canonicalLeafPreparationBanks depth)
  header := leafPreparationHeaderBank (canonicalLeafPreparationBanks depth)
  loop := canonicalLeafWeightSweepBank depth
  work := canonicalLeafWeightSetupBank depth
  copy := canonicalLeafWeightCopyBank depth
  provider := canonicalLeafWeightProviderBank depth i.val ((Nat.le_of_lt_succ i.isLt).trans hLevel)

private theorem canonical_leaf_weight_sweep_bank_injective (depth : ℕ) :
    (canonicalLeafWeightSweepBank depth).Injective := by
  intro i k e
  have h : 483 + i.val = 483 + k.val := congrArg Fin.val e
  exact Fin.ext (Nat.add_left_cancel h)

private theorem canonical_leaf_weight_gather_bank_injective (depth : ℕ) :
    (canonicalLeafWeightGatherBank depth).Injective := by
  intro i k e
  have h : 494 + i.val = 494 + k.val := congrArg Fin.val e
  exact Fin.ext (Nat.add_left_cancel h)

private theorem canonical_leaf_weight_stages_separate {depth level : ℕ} (hLevel : level ≤ depth)
    (i : Fin (level + 1)) : (canonicalLeafWeightStageBanks depth level hLevel i).Separate := by
  refine ⟨canonical_leaf_weight_sweep_bank_injective _, canonical_leaf_weight_setup_bank_injective _,
    canonical_leaf_weight_copy_bank_injective _,
    canonical_leaf_weight_provider_bank_injective _ _ ((Nat.le_of_lt_succ i.isLt).trans hLevel),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a b h
    have hv := congrArg Fin.val h
  · change 501 + a.val = 65 + b.val at hv
    omega
  · change 501 + a.val = 65 + (144 + b.val) at hv
    omega
  · change 501 + a.val = 483 + b.val at hv
    omega
  · change 501 + a.val = 552 + (leafPackedOracleRegisters depth + 180) + b.val at hv
    omega
  · change 501 + a.val = 545 + b.val at hv
    omega
  · change 552 + (leafPackedOracleRegisters depth + 180) + a.val = 483 + b.val at hv
    omega
  · change 552 + (leafPackedOracleRegisters depth + 180) + a.val = 65 + (144 + b.val) at hv
    omega
  · change 545 + a.val = 483 + b.val at hv
    omega
  · change 545 + a.val = 552 + (leafPackedOracleRegisters depth + 180) + b.val at hv
    omega

private def canonicalLeafWeightKeep (depth : ℕ) (i : Fin (canonicalLeafCallbackRegisters depth)) : Prop :=
  i.val < 231 ∨ i = canonicalLeafWeightDigitReg depth ∨
    552 ≤ i.val ∧ i.val < 552 + (leafPackedOracleRegisters depth + 180)

private theorem canonical_leaf_weight_keep_outside {depth : ℕ} {i : Fin (canonicalLeafCallbackRegisters depth)}
    (h : 231 ≤ i.val) (hDigit : i.val ≠ 460 + 19)
    (hSummary : i.val < 552 ∨ 552 + (leafPackedOracleRegisters depth + 180) ≤ i.val) :
    ¬canonicalLeafWeightKeep depth i := by
  rintro (hi | hi | ⟨hi, hj⟩)
  · omega
  · exact hDigit (congrArg Fin.val hi)
  · omega

private theorem canonical_leaf_weight_keep_summary {depth level : ℕ} (hLevel : level ≤ depth)
    (k : Fin (leafPackedOracleRegisters level + 180)) :
    canonicalLeafWeightKeep depth (canonicalLeafSummaryBank depth level hLevel k) := by
  right
  right
  have h := recursive_selector_registers_monotone 7 hLevel
  simp only [leafPackedOracleRegisters, recursiveSelectorOracleRegisters] at h k ⊢
  change 552 ≤ 552 + k.val ∧ 552 + k.val < _
  omega

/-- The occupied leaf runs one dimension initializer and one descending weight gather. -/
noncomputable def canonicalLeafWeightCode (mode : ServerSetupMode) (depth jStar level : ℕ)
    (hLevel : level ≤ depth) : Code Basis.standard (canonicalLeafCallbackRegisters depth) :=
  let loop := canonicalLeafWeightSweepBank depth
  let gather := canonicalLeafWeightGatherBank depth
  let digits := canonicalLeafWeightDigitReg depth
  let result := canonicalLeafWeightReg mode depth
  let emit := canonicalDecodingWeightStagesCode jStar (level + 1) loop
    (canonicalLeafWeightStageBanks depth level hLevel)
  .seq (canonicalLeafWeightInitCode depth jStar level)
    (canonicalDecodingWeightPreparationCode level loop gather digits result emit)

private theorem prep_component_moduli_le_workspace {H J jStar count : ℕ} :
    prepComponentModuliBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count := by
  unfold prepComponentWorkspaceEnd prepComponentScalarBase
  omega

/-- Preserve the decoded words and all normalized records across an independent scratch call. -/
theorem PrepComponentResult.frame_below_workspace
    {H J jStar count slot : ℕ} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {origin x y : Data 144} (h : PrepComponentResult H J jStar count slot trunc hStar origin x)
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot y)
    (hValid : y.regs 94 = x.regs 94)
    (hMem : ∀ a < prepComponentWorkspaceEnd H J jStar count, y.mem a = x.mem a) :
    PrepComponentResult H J jStar count slot trunc hStar origin y := by
  refine ⟨hLayout, hValid ▸ h.valid, ?_, ?_⟩
  · intro i hv n j u tower hj p hd
    obtain ⟨hPath, hGeom, hDesc⟩ := h.occupied i (hValid.symm.trans hv) u tower hj p hd
    let stage := certifiedStage trunc hStar hj
    have hShape := geometryWorkspace_decodedPathOfTrace stage.trace_valid.1 (stage.trace.label p.1).val
      (stage.trace.label p.1).property
    have hjTop : j ≤ J := u.stage_eq.trans_le (Nat.sub_le ..)
    have hEnd := canonical_prep_path_ends_before_moduli (H := H) i hjTop hj.le
    have hMod : prepComponentModuliBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count :=
      prep_component_moduli_le_workspace
    refine ⟨hPath.frame (fun a _ ha => ?_), hGeom.frame (fun a _ ha => ?_), hDesc.frame (fun a _ ha => ?_)⟩
    · exact hMem a ((hShape.length_words ▸ ha).trans_le (hEnd.1.trans hMod))
    · exact hMem a ((hShape.geometry_length ▸ ha).trans_le (hEnd.2.trans hMod))
    · change a < prepComponentDescriptorBase H count + 6 * i.val + 6 at ha
      have hDescEnd : prepComponentDescriptorBase H count + 6 * i.val + 6 ≤ prepComponentPathBase H count := by
        unfold prepComponentDescriptorBase prepComponentPathBase
        have hk := Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt i.isLt)
        rw [Nat.mul_succ] at hk
        omega
      exact hMem a (ha.trans_le (hDescEnd.trans ((Nat.le_add_right ..).trans hMod)))
  · intro a ha
    exact (hMem a (ha.trans_le ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
      prep_component_moduli_le_workspace)))).trans (h.preservedPrefix a ha)

private theorem leaf_weight_row_length {n J jStar k : ℕ} {cfg : Configuration jStar}
    (e : DecodingWeightStageEntry n J jStar k cfg) :
    e.rowLength = targetLength J jStar (k + 1) := by
  change maskLength (targetLength J jStar k) (selectorDegree jStar k * lagrangeQueryCap e.j) = _
  rw [targetLength, e.task.stage_eq]

set_option maxHeartbeats 3500000 in
open Classical in
/-- Load the ordered decoding digits, evaluate each stage row in the current
RAM state, and retain the coefficient and packed summaries. -/
theorem canonical_leaf_weight_execBounded
    {n t jStar W j : ℕ} {mode : ServerSetupMode} {b : Fin (t + 1)}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (q : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (payload : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hb : CanonicalLeafPreparationBounds mode n t jStar W b) :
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
    hb.selector.room.component level hLevel H
  have hMod : J + 1 ≤ span := hb.selector.room.moduli
  have hScalarRoom : level * truncationBlocks J jStar ≤ span :=
    (Nat.mul_le_mul_right _ hLevel).trans hb.selector.room.scalars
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
    hj hLevel κ p q hx hSummary hb.width_pos hStage hSizes hRoot hRoom
    (hb.selector.scratch.of_le hFrontier) hFrontier (Nat.le_add_right ..) hWork hMod hArch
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
      (hAncestry k) e.component hk hn ht hTree hb.selector le_rfl hkPrefix hPrepared haFrame.valid hDescs hScalars).mask_coord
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
  have hCount : Fits W count := hb.selector.scratch.of_le (by change count ≤ H + n; omega)
  have hLeft : left ≤ L := by dsimp only [left, L]; omega
  have hLeftScratch : left ≤ limit := by dsimp only [left, limit]; omega
  have hWidth (k : Fin count) : lagrangeWidth (entries k).j < W := by
    have hjTop := (entries k).task.stage_eq.trans_le (Nat.sub_le ..)
    exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hjTop)) _).trans_lt hb.selector.initial_width
  have hWidthSpan (k : Fin count) : 2 * lagrangeWidth (entries k).j ≤ span := by
    have hjTop := (entries k).task.stage_eq.trans_le (Nat.sub_le ..)
    have hMono : lagrangeWidth (entries k).j ≤ lagrangeWidth J :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hjTop)) _
    have hCompletion : 4 * lagrangeWidth J ≤ span := hb.selector.room.completion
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
    have hCompletion : 4 * lagrangeWidth J ≤ span := hb.selector.room.completion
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
    have hk := hb.selector.parent_words k.val (Nat.le_of_lt_succ k.isLt)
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
    hb.width_pos hb.selector.scratch hCount hLeft hLeftScratch hSpace hSummaryEnd hSummaryBelow hPre hDescriptor
    (fun k hk => (hb.selector.dimensions k (Nat.le_of_lt_succ hk)).caps)
    (fun k hk => (hb.selector.dimensions k (Nat.le_of_lt_succ hk)).query)
    (fun k => hb.selector.scratch.of_le (by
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
    hb.width_pos haInit.count haInit.one haInit.base haInit.frontier haInit.digitBase
    haInit.digits_below_base haInit.rows_below_frontier hSpace (hb.selector.scratch.of_le hLimit) hLimit
    (Nat.le_add_right ..) (by dsimp only [left]; omega) (by dsimp only [limit, summaryBase]; omega)
    hWork hMod hWeights
  exact ⟨y, ha.seq hy, hyFrame, hySummary, hyWeight⟩

end DesignPIR.Lib.TreeServers
