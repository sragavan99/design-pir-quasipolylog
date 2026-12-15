import DesignPIR.Lib.TreeServers.CanonicalLeafWeights
import DesignPIR.Lib.TreeServers.CanonicalLeafTerminalSummaries
import DesignPIR.Lib.TreeServers.CanonicalLeafTerminalSummaryBounds
import DesignPIR.Lib.TreeServers.CanonicalLeafWeightBounds

/-! The shared occupied continuation for the canonical TREE callbacks. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain TwoServers

set_option autoImplicit false

/-- Execute the normalization, ancestor scalars, terminal summaries, and decoding weight in order. -/
noncomputable def canonicalLeafOccupiedCode {t : ℕ} (ht : 2 ≤ t) (jStar : ℕ)
    (mode : ServerSetupMode) (b : Fin (t + 1)) :
    Code Basis.standard (canonicalLeafCallbackRegisters (Nat.clog 2 (t + 1))) :=
  let depth := Nat.clog 2 (t + 1)
  let level := serverLeafLevel t b
  let hLevel := (server_leaf_level_lt_clog ht b).le
  let banks := canonicalLeafPreparationBanks depth
  let summary := canonicalLeafSummaryBank depth level hLevel
  let lookupDepth := leafTerminalSummaryLookupDepth jStar level
  .seq (sharedDescriptorNormalizeCode banks (level + 1)) <|
  .seq (canonicalAncestorScalarSweepCode (banks.fold 5) (leafPreparationDecoderBank banks)
    (leafPreparationHeaderBank banks) (canonicalLeafScalarBank depth) jStar level) <|
  .seq (canonicalLeafSummariesCode banks (canonicalLeafSummaryInitBank depth) jStar level lookupDepth summary)
    (canonicalLeafWeightCode mode depth jStar level hLevel)

set_option maxHeartbeats 3200000 in
open Classical in
/-- Each occupied component uses the canonical summary words and decoding coefficient. -/
theorem canonical_leaf_occupied_execBounded {n t jStar W j : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t)
    (_hcounts : Statements.lem_depir_counts) (hn : 2 ≤ n)
    (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (mode : ServerSetupMode) (hMode : mode ≠ .prep) (b : Fin (t + 1))
    (hb : CanonicalLeafPreparationBounds mode n t jStar W b)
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
  have hWork : prepComponentWorkspaceEnd H J jStar count ≤ H + span := hb.selector.room.component level hLevel.le H
  have hMod : J + 1 ≤ span := hb.selector.room.moduli
  have hStageTable : prepComponentModuliBase H J jStar count ≤ H + span := by
    apply Nat.le_trans _ hWork
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  have hModBelow : prepComponentModuliBase H J jStar count ≤ L := hStageTable.trans (by dsimp only [L]; omega)
  have hSlotVal : (u.childComponentCoord cfg hj (κ, p)).val = i.divNat.val := (congrArg Fin.val hSlot).symm
  obtain ⟨a, ha, haPrep, haValid, haNorm, haMem, haRegs⟩ :=
    shared_descriptor_normalize_execBounded banks hp hv hb.selector.scratch hModBelow hStageTable
  have haFold := hx.frame_scratch hb.width_pos (fun k _ => haRegs _ (fun l _ => by
    intro he
    have hh : 65 + l.val = 0 + k.val := congrArg Fin.val he
    omega)) (fun addr haddr => haMem addr (Or.inl (haddr.trans_le (Nat.le_add_right ..))))
  have haComp : a.regs banks.component = i.divNat.val := (haRegs _ (fun l _ => by
    intro he
    have hh : 65 + l.val = 64 := congrArg Fin.val he
    omega)).trans hComponent
  have hScalarSpace := ancestor_scalar_space_of_prefix hb.width_pos hb.selector.field hb.selector.initial_width.le hStage
    hb.selector.scratch (show H + 4 * span ≤ L by dsimp only [L]; omega) hWork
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
    ⟨haFold.frame_scratch hb.width_pos (fun k _ => hcRegs _ (fun l => hScalarFold l k))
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
    canonical_leaf_summaries_execBounded hMode tower trunc hStar u hj hu κ p q payload value banks init summary
      (canonical_leaf_summary_init_bank_injective _) (canonical_leaf_summary_bank_injective _ _ _)
      hInitSeparate hInitFold hInitWork hInitComp hSummaryFold hSummaryWork hSummaryComp hn ht hTree hb
      hSpace hSummaryBounds.span_pos hSummaryBounds.power hSummaryBounds.square hLevels hWidth hDegree
      hSummaryBounds.lookup_fit hLookup hOrdinal hSummaryBounds.summary_width hSlot hcFrame hcDesc hcScalars
  have hdNorm := hcNorm.frame_below_workspace hdFrame.prepared.ancestors.layout (hdFrame.valid.trans hcFrame.valid.symm)
    (fun addr haddr => hdMem addr (haddr.trans_le (hWork.trans (show H + span ≤ H + 3 * span by omega))))
  obtain ⟨y, hy, hyFrame, hySummary, hyWeight⟩ :=
    canonical_leaf_weight_execBounded tower trunc hStar u hj hu κ p q payload value hn ht hTree hb
      hWeightBounds.dimensions hWeightBounds.root hWeightBounds.digits_room hWeightBounds.row_room
      hSlot hdFrame hdNorm hdDesc hdScalars hdSummary
  exact ⟨y, ha.seq (hc.seq (hd.seq hy)), hyFrame.fold, hyFrame.component, hyFrame.valid, hyFrame.prepared,
    hySummary, hyWeight⟩

end DesignPIR.Lib.TreeServers
