import DesignPIR.Lib.RTreeTime.DirectFinalSummaryBranches
import DesignPIR.Lib.RTreeTime.DirectFinalSummaryProgram
import DesignPIR.Lib.RTreeTime.DirectOccupiedPrograms

/-! Fill the occupied TREE leaf's summaries and retain the state consumed by weight selection. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr RTwoTime Summaries SummariesAlt Tables TreeBuild TreeMain TreeServers

open private prefixDecoder prefixHeader LeafPreparationHeaderAt.frame from DesignPIR.Lib.TreeServers.LeafPreparationPrefix
open private PrepComponentLayoutRegisters.frame from DesignPIR.Lib.TreeServers.PrepRegionSource

set_option autoImplicit false

/-- Mount the wide summary workspace and publish its packed summary pointer. -/
noncomputable def directOccupiedSummaryCode {r level : ℕ} (banks : LeafPreparationBanks r)
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (outputs : DirectOccupiedOutputRegs r) (jStar : ℕ) (stages : DirectSelectorStages) :
    Code Basis.standard r :=
  .seq (directFinalSummaryProgramCode banks native jStar (directFinalPackedCoordinateCode stages level))
    (.op (.copy outputs.summary (directFinalSummaryOutputBank native 0)))

noncomputable def directOccupiedSummaryTime (n J jStar level : ℕ) (prepTime rowTime : ℕ → ℕ) : ℕ :=
  directFinalSummaryProgramTime (J - level * jStar) jStar level
    (directFinalPackedCoordinateTime n J jStar level prepTime rowTime) + 1

/-- The summary bank and its public output slot are disjoint from the existing
component, fold and terminal multiplier registers. -/
structure DirectOccupiedSummaryPlacement {r level : ℕ} (banks : LeafPreparationBanks r)
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r) (outputs : DirectOccupiedOutputRegs r) : Prop where
  injective : native.Injective
  decoder : ∀ i k, leafPreparationDecoderBank banks i ≠ native k
  header : ∀ i k, leafPreparationHeaderBank banks i ≠ native k
  fold : ∀ i k, banks.fold i ≠ native k
  component : ∀ k, banks.component ≠ native k
  arrays : ∀ i k, directOccupiedMultiplierOutputs outputs i ≠ native k
  arrayDecoder : ∀ i k, directOccupiedMultiplierOutputs outputs i ≠ leafPreparationDecoderBank banks k
  summaryDecoder : ∀ i, outputs.summary ≠ leafPreparationDecoderBank banks i
  summaryHeader : ∀ i, outputs.summary ≠ leafPreparationHeaderBank banks i
  summaryFold : ∀ i, outputs.summary ≠ banks.fold i
  summaryComponent : outputs.summary ≠ banks.component
  summaryArrays : ∀ i, outputs.summary ≠ directOccupiedMultiplierOutputs outputs i

private theorem DirectLeafPreparedComponent.summary_frame
    {r W H J jStar level slot span : ℕ} {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {origin x y : Data r}
    (h : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hj : jStar < J) (hJ : 3 ≤ J)
    (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span) (hModuli : J + 1 ≤ span)
    (hMem : ∀ a < H + 3 * span, y.mem a = x.mem a)
    (hLayout : ∀ k : Fin 144, 128 ≤ k.val → y.regs (decoder k) = x.regs (decoder k))
    (hFlag : y.regs (decoder 94) = x.regs (decoder 94))
    (hHeader : ∀ k, y.regs (header k) = x.regs (header k)) :
    DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin y := by
  have hs := h.summary_reference hj hJ hWork hModuli hMem
  refine ⟨⟨PrepComponentLayoutRegisters.frame hs.ancestors.layout hLayout, ?_, ?_, ?_,
    hs.ancestors.component, hs.ancestors.preservedPrefix⟩, LeafPreparationHeaderAt.frame h.headerAt (fun i _ => hHeader i), ?_⟩
  · rw [show (y.comap decoder).regs 94 = x.regs (decoder 94) from hFlag]
    exact hs.ancestors.valid
  · intro hDone hValid
    exact hs.ancestors.root hDone (hFlag.symm.trans hValid)
  · intro i hi hDone hValid
    exact hs.ancestors.rows i hi hDone (hFlag.symm.trans hValid)
  · intro hValid
    obtain ⟨hMod, hDegree, hStages⟩ := hs.modulus (hFlag.symm.trans hValid)
    exact ⟨(hHeader 1).trans hMod, hDegree, hStages⟩

set_option maxHeartbeats 2100000 in
open Classical in
/-- The admitted occupied summary computes all scan words and supplies the
after-scalars invariant required by the independent weight program. -/
theorem direct_occupied_summary_execBounded
    {r n t jStar W L T : ℕ} {b : Fin (t + 1)}
    (ht : 2 ≤ t) (hn : 2 ≤ n) (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hArith : n + L ≤ 2 ^ W)
    (hAdm : DirectWideAdmission n t jStar W L T b) (hb : DirectFinalSummaryBounds n t jStar W L b)
    (banks : LeafPreparationBanks r) (outputs : DirectOccupiedOutputRegs r)
    (native : Fin (directFinalSummaryOracleRegisters (serverLeafLevel t b) + 194) → Fin r)
    (place : DirectOccupiedSummaryPlacement banks native outputs)
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let maxDepth := Nat.clog 2 (t + 1)
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let cfg := configuration tower trunc hStar
    ∀ {j : ℕ} (u : TaskAt n J jStar level j) (hj : jStar < j) (_hu : CanonicalTaskAncestry cfg u)
      (db : Bits n) (query : Bits (targetLength J jStar (level + 1)))
      (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
      (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels) (x : Data r),
    (∀ mem, CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span i.divNat.val mem →
      DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := span)
        (level := level) (slot := i.divNat.val) stages prepTime rowTime tower trunc hStar mem) →
    (∀ k, level = k + 1 → ∀ l,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global l)) →
    (stages.code level).Preserves (directFinalProviderRecordReg level) →
    DirectOccupiedAfterScalars (W := W) (b := b.val) (maxDepth := maxDepth)
      banks outputs tower trunc hStar u hj db query i κ p x →
    ∃ y, ExecBounded W L (directOccupiedSummaryCode banks native outputs jStar stages) x y
        (directOccupiedSummaryTime n J jStar level prepTime rowTime) ∧
      DirectOccupiedAfterScalars (W := W) (b := b.val) (maxDepth := maxDepth)
        banks outputs tower trunc hStar u hj db query i κ p y ∧
      (∃ ζ, DirectOccupiedTerminalArrays u cfg hj query κ p outputs (H + 9 * span) ζ y) := by
  dsimp only
  intro j u hj hu db query i κ p x hContinuation hPrepare hRecord hx
  have hStageEq := u.stage_eq
  subst j
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let j := J - level * jStar
  let maxDepth := Nat.clog 2 (t + 1)
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount maxDepth
  let ws := directFinalSummaryWorkspace H J jStar level span
  let cfg := configuration tower trunc hStar
  let decoder := leafPreparationDecoderBank banks
  let header := leafPreparationHeaderBank banks
  have hLevel := server_leaf_level_lt_clog ht b
  have hScalarRoom : level * truncationBlocks J jStar ≤ span :=
    (Nat.mul_le_mul_right (truncationBlocks J jStar) hLevel.le).trans hAdm.room.scalars
  obtain ⟨hStage, hJ, hJFit, hChild, _, hFit, hWork⟩ := direct_wide_prefix_admission hn ht hStar hTree hArith hAdm
  change prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span at hWork
  obtain ⟨⟨origin, hSlot, hFold, hComp, hPrep, hValid, hRows, hSources⟩, hScalars⟩ := hx
  have hSlotVal := congrArg Fin.val hSlot
  have hFromPrefix (mem : ℕ → ℕ) (hm : ∀ a < H + 3 * span, mem a = x.mem a) :
      CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span i.divNat.val mem :=
    hScalars.frame_slice hScalarRoom (fun addr _ ha => hm addr ha)
  have hProvider := direct_final_summary_provider_of_retained stages prepTime rowTime tower trunc hStar u hj hu κ p
    (hAdm.selector_ancestry_bounds ht) hJ hPrep hValid hWork hAdm.room.moduli hSlotVal
    (fun mem hm => hContinuation mem (hFromPrefix mem hm))
  obtain ⟨hPath, hGeometry, hModuli⟩ := direct_final_summary_sources tower trunc hStar u hj κ p hPrep hValid hSlotVal
  have hChild' : lagrangeWidth (j - 1) ≤ W := by
    apply Nat.le_trans _ hChild.le
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (Nat.sub_le_sub_right (Nat.sub_le ..) 1))) _
  have hField := direct_final_field_action stages prepTime rowTime tower trunc hStar hAdm hb x.mem
    u hj κ p query hProvider hPrepare hRecord hChild' hPath hModuli
  have hQueryBounds := direct_final_query_bounds hAdm query
  have hQuery : 3 + (pack W query).length ≤ ws.readonlyEnd :=
    hQueryBounds.2.2.trans (by change H ≤ H + 3 * span; omega)
  obtain ⟨coordinate, hBranch⟩ := direct_final_summary_branch tower trunc hStar u hj hu κ p query x.mem
    stages prepTime rowTime (hb.branchBounds hAdm) hQuery hGeometry (hb.packed_shared_fit u tower trunc hStar hj p) hField
  have hInput := DirectLeafInvariant.holds_packed_inputs (db := db) (query := query) hAdm.setup.width_pos
    hFold.inputFrame hAdm.setup.endpoint_fit hAdm.setup.endpoint
  have hSummaryWidth : summaryLength jStar (Fintype.card u.Alphabet) ≤ W := by
    rw [u.alphabet_card, alphabet_bits_eq]
    exact hb.summary_width
  have hWorkspace : ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L :=
    hb.workspace
  have hBelowSummary : H + span ≤ ws.summaries := by
    change H + span ≤ H + 8 * span
    omega
  have hWorkEnd : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L :=
    hWork.trans (hBelowSummary.trans ((Nat.le_add_right ..).trans (hWorkspace.pairsStart.trans
      (hWorkspace.pairs_le_oracle.trans (hWorkspace.oracle_le_scratchEnd.trans hWorkspace.bound)))))
  obtain ⟨a, ha, haSummary, haFrame, haRegs, haMem⟩ := direct_final_summary_program_execBounded
    banks native place.injective place.decoder place.header place.fold tower trunc hStar u hj query κ p
    (directFinalPackedCoordinateCode stages level) coordinate
    (DirectFinalSweepReady J jStar level H span W query x.mem coordinate) hBranch.callback hPrep hValid
    (fun s hs hValid _ hRecord => hBranch.load native place.injective place.decoder hs hValid hSlotVal hRecord
      hJ hb.cutoff_width hb.parent_width hFit hWorkEnd)
    (fun s v c hS hInit hFits hFrame hRegs => by
      have hKeep : ∀ a < ws.readonlyEnd, c.mem a = v.mem a :=
        fun addr ha => hFrame _ (.inl (ha.trans_le hWorkspace.readonly_le_stack))
      exact hS ▸ hInit.sweepReady_after_stack_clear hBranch.frame hRegs hKeep hQuery hFits)
    hFold.inputFrame.registers.firstPayload hFold.inputFrame.registers.queryLength
    (hFold.inputFrame.registers.firstPayload ▸ hInput.query_holds)
    hWorkspace hWork hStage.le hb.span_pos hAdm.setup.width_pos hFit hJFit hb.power hb.square hb.coordinates_fit hSummaryWidth
  let y := a.set outputs.summary (a.regs (directFinalSummaryOutputBank native 0))
  have hyCopy : ExecBounded (B := Basis.standard) W L
      (.op (.copy outputs.summary (directFinalSummaryOutputBank native 0))) a y 1 :=
    ExecBounded.copy
  have hKeep (k : Fin r) (hNative : ∀ l, native l ≠ k)
      (hDec : ∀ l : Fin 144, 104 ≤ l.val → l.val < 110 → decoder l ≠ k) (hCopy : k ≠ outputs.summary) :
      y.regs k = x.regs k := (Data.set_regs_of_ne hCopy _).trans (haRegs k hNative hDec)
  have hFoldKeep (k : Fin 64) : y.regs (banks.fold k) = x.regs (banks.fold k) :=
    hKeep _ (fun l => (place.fold k l).symm) (fun l _ _ => (banks.foldSeparate k (prefixDecoder l)).symm)
      (place.summaryFold k).symm
  have hDecKeep (k : Fin 144) (hk : k.val < 104 ∨ 110 ≤ k.val) : y.regs (decoder k) = x.regs (decoder k) := by
    apply hKeep _ (fun l => (place.decoder k l).symm) _ (place.summaryDecoder k).symm
    intro i hi hlo h
    have he := congrArg Fin.val (banks.workInjective h)
    change i.val = k.val at he
    omega
  have hHeaderKeep (k : Fin 7) : y.regs (header k) = x.regs (header k) := by
    apply hKeep _ (fun l => (place.header k l).symm) _ (place.summaryHeader k).symm
    intro i _ _ h
    have he := congrArg Fin.val (banks.workInjective h)
    change i.val = 144 + k.val at he
    have := i.isLt
    omega
  have hComponentKeep : y.regs banks.component = x.regs banks.component :=
    hKeep _ (fun l => (place.component l).symm) (fun l _ _ => (banks.componentSeparate _).symm) place.summaryComponent.symm
  have hArrayKeep (k : Fin 3) : y.regs (directOccupiedMultiplierOutputs outputs k) =
      x.regs (directOccupiedMultiplierOutputs outputs k) :=
    hKeep _ (fun l => (place.arrays k l).symm) (fun l _ _ => (place.arrayDecoder k l).symm)
      (place.summaryArrays k).symm
  have hyMem : ∀ addr < H + 8 * span, y.mem addr = x.mem addr := haMem
  have hMem3 : ∀ addr < H + 3 * span, y.mem addr = x.mem addr :=
    fun addr ha => hyMem _ (ha.trans_le (by omega))
  have hBelowWork : prepComponentModuliBase H J jStar (level + 1) ≤ H + span := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at hWork
    omega
  have hyRows := hRows.frame hArrayKeep
    (fun k hk => hyMem _ ((Nat.add_lt_add_left hk _).trans_le
      ((hRows.bounds hWork).1.trans hBelowSummary)))
    (fun k hk => hyMem _ ((Nat.add_lt_add_left hk _).trans_le
      ((hRows.bounds hWork).2.trans hBelowSummary)))
  have hyPrep : DirectLeafPreparedComponent decoder header W H J jStar level i.divNat.val span trunc hStar origin y :=
    hPrep.summary_frame (hj.trans_le (Nat.sub_le ..)) hJ hWork hAdm.room.moduli hMem3
      (fun k hk => hDecKeep k (Or.inr (by omega))) (hDecKeep 94 (by decide)) hHeaderKeep
  have hzSummary : y.regs outputs.summary = ws.summaries :=
    (Data.set_regs_self ..).trans haSummary.base_eq
  refine ⟨y, ha.seq hyCopy, ⟨⟨origin, hSlot, hFold.frame_scratch hAdm.setup.width_pos
    (fun k _ => hFoldKeep k) (fun addr ha => hyMem addr (ha.trans_le ((Nat.le_add_right H span).trans hBelowSummary))),
    hComponentKeep.trans hComp, hyPrep, (hDecKeep 94 (by decide)).trans hValid, hyRows,
    hSources.frame hJ (fun addr ha => hyMem addr (ha.trans_le (hBelowWork.trans hBelowSummary)))⟩,
    hFromPrefix y.mem hMem3⟩, ?_⟩
  have hBelowPairs : H + span ≤ H + 9 * span := by omega
  refine ⟨certifiedStageTerminalScalar (certifiedStage trunc hStar hj) p.1, hyRows.count, hyRows.mask, hyRows.scalar,
    ?_, (hyRows.bounds hWork).1.trans hBelowPairs, (hyRows.bounds hWork).2.trans hBelowPairs,
    hzSummary.symm ▸ hWorkspace.pairsStart, hyRows.functional⟩
  intro ν
  rw [hzSummary]
  change a.mem (ws.summaries + ν.val) = _
  rw [← haSummary.base_eq]
  exact direct_final_summary_scan_words haSummary ν

end DesignPIR.Lib.RTreeTime
