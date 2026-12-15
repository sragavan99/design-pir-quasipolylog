import DesignPIR.Lib.RTreeTime.DirectFinalCoordinateEval
import DesignPIR.Lib.RTreeTime.DirectFinalSummaryPrelude
import DesignPIR.Lib.RTreeTime.DirectFinalSummaryStack
import DesignPIR.Lib.RTreeTime.DirectFinalSummarySweep

/-! Assemble the checked direct terminal summary program for an occupied leaf. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit SummariesAlt Tables TreeBuild TreeMain TreeServers TwoServers

open private prefixDecoder prefixHeader from DesignPIR.Lib.TreeServers.LeafPreparationPrefix

set_option autoImplicit false

/-- Select the leaf row, mount the coordinate and entry arguments, clear the stack, and write the summary array. -/
noncomputable def directFinalSummaryProgramCode {r level : ℕ} (banks : LeafPreparationBanks r)
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (jStar : ℕ) (evaluate : Code Basis.standard (directFinalSummaryOracleRegisters level + 184)) :
    Code Basis.standard r :=
  let decoder := leafPreparationDecoderBank banks
  .seq (directFinalSummaryPreludeCode banks native) <| .seq
    (directFinalSummaryInitCode native (leafPreparationHeaderBank banks) decoder banks.fold jStar
      (directFinalSummaryCoordinateInitCode native decoder jStar)) <| .seq
    (directFinalSummaryStackClearCode native jStar) (directFinalSummarySweepCode native jStar evaluate)

/-- Exact row selection, setup, stack initialization, and packed summary steps. -/
noncomputable def directFinalSummaryProgramTime (j jStar level evalTime : ℕ) : ℕ :=
  directFinalSummaryPreludeTime level + ((directFinalSummaryCoordinateInitTime level + 43) +
    (directFinalSummaryStackClearTime j jStar +
      summaryWordsTime (truncationBlocks j jStar) (leafTerminalCoordinateCount jStar (alphabetBits jStar level))
        (directFinalSummaryPrepareTime j jStar level + evalTime + 4)))

set_option maxHeartbeats 1500000 in
/-- Run the final summary program from accepted retained geometry and the existing packed query.
The exact coordinate callback supplies the field values in canonical table order. -/
theorem direct_final_summary_program_execBounded
    {r W L n J jStar level j H span slot evalTime : ℕ}
    (banks : LeafPreparationBanks r)
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (hNative : native.Injective)
    (hDecoderSep : ∀ i k, leafPreparationDecoderBank banks i ≠ native k)
    (hHeaderSep : ∀ i k, leafPreparationHeaderBank banks i ≠ native k)
    (hFoldSep : ∀ i k, banks.fold i ≠ native k)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (hj : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (evaluate : Code Basis.standard (directFinalSummaryOracleRegisters level + 184))
    (coordinateReady : Data 87 → Prop) (ready : Data (directFinalSummaryOracleRegisters level + 184) → Prop)
    {origin x : Data r} :
    let decoder := leafPreparationDecoderBank banks
    let header := leafPreparationHeaderBank banks
    let ws := directFinalSummaryWorkspace H J jStar level span
    DirectFinalSummaryCoordinateCall (W := W) (L := L) (H := H) (stride := span)
      (scratch := ws.pairs) (scratchWords := ws.scratchWords) (evalTime := evalTime)
      u (configuration tower trunc hStar) hj query κ p evaluate ready →
    DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x →
    x.regs (leafPreparationValidityReg banks) = 1 →
    (∀ a, DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin a →
      a.regs (leafPreparationValidityReg banks) = 1 → a.mem = x.mem →
      (level ≠ 0 → a.regs (directFinalSummaryPrepareBank native 56) = ws.pairs) →
      ∃ b, ExecBounded W L (directFinalSummaryCoordinateInitCode native decoder jStar)
          a b (directFinalSummaryCoordinateInitTime level) ∧
        coordinateReady (b.comap (directFinalSummaryPrepareBank native)) ∧ b.mem = a.mem ∧
        (∀ k, (∀ i, directFinalSummaryPrepareBank native i ≠ k) → b.regs k = a.regs k)) →
    (∀ a b c, a.mem = x.mem →
      DirectFinalSummaryInitAt (W := W) (H := H) (stride := span) native query coordinateReady a b →
      (∀ k < ws.stackWords, Fits W (c.mem (ws.stack + k))) → FrameWords b c ws.stack ws.stackWords →
      (∀ k, c.regs (directFinalSummaryCallbackBank native k) = b.regs (directFinalSummaryCallbackBank native k)) →
      ready (c.comap (directFinalSummaryCallbackBank native))) →
    x.regs (banks.fold 27) = 3 →
    x.regs (banks.fold 11) = targetLength J jStar (level + 1) →
    Block.HoldsList 3 (pack W query) x.mem →
    ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    (level + 1) * jStar ≤ J → 0 < span → 0 < W →
    Fits W L → Fits W J → Fits W (2 ^ (J + 1)) → Fits W (4 * (J + 1) ^ 2 + 32) →
    Fits W (leafTerminalCoordinateCount jStar (alphabetBits jStar level)) →
    summaryLength jStar (Fintype.card u.Alphabet) ≤ W →
    ∃ y, ExecBounded W L (directFinalSummaryProgramCode banks native jStar evaluate) x y
        (directFinalSummaryProgramTime j jStar level evalTime) ∧
      LeafTerminalSummariesAt u (configuration tower trunc hStar) hj query κ p
        (directFinalSummaryOutputBank native 0) (directFinalSummaryOutputBank native 1) ws.summaries y ∧
      SummaryWordsFrame x y ws.summaries (truncationBlocks j jStar) ws.pairs ws.scratchWords ∧
      (∀ k, (∀ i, native i ≠ k) →
        (∀ i : Fin 144, 104 ≤ i.val → i.val < 110 → decoder i ≠ k) → y.regs k = x.regs k) ∧
      (∀ a < ws.summaries, y.mem a = x.mem a) := by
  have hStageEq := u.stage_eq
  subst j
  dsimp only
  intro hCall hPrepared hValid hCoordinate hReady hQueryBase hQueryLength hQuery hWorkspace hWork hStage
    hSpan hW hFit hJ hPower hSquare hCoords hWidth
  let j := J - level * jStar
  let decoder := leafPreparationDecoderBank banks
  let header := leafPreparationHeaderBank banks
  let ws := directFinalSummaryWorkspace H J jStar level span
  have hStackScratch : ws.stack + ws.stackWords ≤ ws.scratchEnd :=
    hWorkspace.stackEnd.trans hWorkspace.oracle_le_scratchEnd
  have hStackBound := hStackScratch.trans hWorkspace.bound
  have hStackFit := hFit.of_le hStackBound
  have hRecordBound : H + 9 * span ≤ L := by
    change H + 13 * span + canonicalSelectorStackWords jStar (j - jStar) ≤ L at hStackBound
    omega
  have hModEnd : prepComponentModuliBase H J jStar (level + 1) ≤ prepComponentWorkspaceEnd H J jStar (level + 1) := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  have hModuliFit := hFit.of_le (hModEnd.trans (hWork.trans (show H + span ≤ L by omega)))
  have hRecordsFit := hFit.of_le hRecordBound
  obtain ⟨a, ha, haPrepared, haRow, haRecord, haMem, haKeep⟩ :=
    direct_final_summary_prelude_execBounded (L := L) banks native hDecoderSep hHeaderSep hPrepared
      hModuliFit hRecordsFit hSpan
  have haValid : a.regs (leafPreparationValidityReg banks) = 1 := by
    refine (haKeep _ ?_ (fun _ => (hDecoderSep 94 _).symm)).trans hValid
    intro i hi _ h
    have hv := congrArg Fin.val (banks.workInjective h)
    change i.val = 94 at hv
    omega
  have haFold (i : Fin 64) : a.regs (banks.fold i) = x.regs (banks.fold i) :=
    haKeep _ (fun k _ _ => (banks.foldSeparate i (prefixDecoder k)).symm) (fun _ => (hFoldSep i _).symm)
  have hHeaderInj : header.Injective := by
    intro i k h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (banks.workInjective h)))
  have hHeaderDecoder (i : Fin 7) : header i ≠ decoder 105 := by
    intro h
    have hv := congrArg Fin.val (banks.workInjective h)
    change 144 + i.val = 105 at hv
    omega
  have hGeneratorBank :=
    direct_final_summary_generator_bank_injective (native := native) (decoder := decoder)
      hNative hHeaderInj hHeaderSep (hDecoderSep 105) hHeaderDecoder
  have hPreorder : Fits W (prepComponentCandidateBase H J jStar (level + 1) level + 1) :=
    hStackFit.of_le (show ws.preorder ≤ ws.stack + ws.stackWords from
      (Nat.le_add_right ..).trans (hWorkspace.preorderEnd.trans
        (hWorkspace.readonly_le_stack.trans (Nat.le_add_right ..))))
  have hCount : Fits W (truncationBlocks j jStar) :=
    hRecordsFit.of_le ((Nat.le_add_left ..).trans hWorkspace.pairsStart)
  obtain ⟨b, hb, hbInit⟩ := direct_final_summary_init_execBounded native header decoder banks.fold hNative
    hHeaderSep hDecoderSep hFoldSep hGeneratorBank query (directFinalSummaryCoordinateInitCode native decoder jStar)
    coordinateReady (hCoordinate a haPrepared haValid haMem haRecord) haPrepared.headerAt
    (haPrepared.modulus haValid).1 haRow ((haFold 27).trans hQueryBase) ((haFold 11).trans hQueryLength)
    (haMem.symm ▸ hQuery) hStage hJ hPower hSquare hPreorder
    (hStackFit.of_le (show ws.stack ≤ ws.stack + ws.stackWords from Nat.le_add_right ..)) hSpan hCount hCoords
  obtain ⟨c, hc, hcStack, hcMem, hcKeep⟩ := direct_final_summary_stack_clear_execBounded native hNative hW
    hbInit.generator.top_reg hbInit.stack hj hStackFit hStackBound
  have hcCallRegs (k : Fin (directFinalSummaryOracleRegisters level + 184)) :
      c.regs (directFinalSummaryCallbackBank native k) = b.regs (directFinalSummaryCallbackBank native k) :=
    hcKeep _ (fun i => direct_final_summary_stack_clear_ne_callback hNative i k)
  have hcOut (k : Fin 4) :
      c.regs (directFinalSummaryOutputBank native k) = b.regs (directFinalSummaryOutputBank native k) :=
    hcKeep _ (fun i => direct_final_summary_stack_clear_ne_output hNative i k)
  have hSumBound := hWorkspace.pairsStart.trans hRecordBound
  obtain ⟨y, hy, hySummary, hyMem, hyKeep⟩ :=
    direct_final_summary_sweep_execBounded native hNative tower trunc hStar u hj query κ p evaluate ready
      hCall hW hWidth (hFit.of_le hSumBound) hSumBound (Or.inr hWorkspace.pairsStart)
      ((hcOut 0).trans hbInit.base) ((hcOut 1).trans hbInit.terminals)
      ((hcOut 2).trans hbInit.coordinates) ((hcOut 3).trans hbInit.degree)
      (hReady a b c haMem hbInit hcStack hcMem hcCallRegs)
  have hPairsStack := hWorkspace.pairs_le_descriptors.trans (hWorkspace.descriptors_le_frames.trans
    (hWorkspace.frames_le_stream.trans hWorkspace.stream_le_stack))
  have hClearEnd : ws.stack + ws.stackWords ≤ ws.pairs + ws.scratchWords := by
    rw [hWorkspace.scratch_eq]
    exact hStackScratch
  have hFrame : SummaryWordsFrame x y ws.summaries (truncationBlocks j jStar) ws.pairs ws.scratchWords := by
    intro k hOut hScratch
    have hStack : OutsideWords ws.stack ws.stackWords k :=
      hScratch.elim (fun h => Or.inl (h.trans_le hPairsStack)) (fun h => Or.inr (hClearEnd.trans h))
    exact (hyMem k hOut hScratch).trans ((hcMem k hStack).trans ((congrFun hbInit.mem k).trans (congrFun haMem k)))
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), hySummary, hFrame, ?_, ?_⟩
  · intro k hOut hRows
    exact (hyKeep k hOut).trans ((hcKeep k (fun i => hOut _)).trans
      ((hbInit.registers k hOut).trans (haKeep k hRows (fun _ => hOut _))))
  · intro k hk
    exact hFrame k (Or.inl hk) (Or.inl (hk.trans_le (Nat.le_trans (Nat.le_add_right ..) hWorkspace.pairsStart)))

/-- The fixed prelude and register setup fit below 128 steps. Stack initialization and the
coordinate sweep carry their own stage-power allowances. -/
theorem direct_final_summary_program_time_le {J j jStar level evalTime : ℕ} {Csweep : ℝ}
    (hStar : 1 ≤ jStar) (hj : jStar ≤ j) (hTop : j ≤ J)
    (hSweep : (summaryWordsTime (truncationBlocks j jStar) (leafTerminalCoordinateCount jStar (alphabetBits jStar level))
      (directFinalSummaryPrepareTime j jStar level + evalTime + 4) : ℝ) ≤
      (2 : ℝ) ^ (Csweep * (J : ℝ) ^ (2 * level + 3))) :
    (directFinalSummaryProgramTime j jStar level evalTime : ℝ) ≤
      (2 : ℝ) ^ ((max 7 (max 69 Csweep + 1) + 1) * (J : ℝ) ^ (2 * level + 3)) := by
  have hJ := hStar.trans (hj.trans hTop)
  have hSetup : directFinalSummaryPreludeTime level + (directFinalSummaryCoordinateInitTime level + 43) ≤ 128 := by
    unfold directFinalSummaryPreludeTime directFinalSummaryCoordinateInitTime
    by_cases hLevel : level = 0 <;> simp [hLevel]
  have hP : (1 : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) :=
    one_le_pow₀ (by exact_mod_cast hJ)
  have hInit : ((directFinalSummaryPreludeTime level + (directFinalSummaryCoordinateInitTime level + 43) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (7 * (J : ℝ) ^ (2 * level + 3)) := by
    calc
      _ ≤ (128 : ℝ) := by exact_mod_cast hSetup
      _ = (2 : ℝ) ^ (7 : ℕ) := by norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        change (7 : ℝ) ≤ 7 * (J : ℝ) ^ (2 * level + 3)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (by norm_num : 0 ≤ (7 : ℝ))
  have hClear := direct_final_summary_stack_clear_time_le (level := level) hStar hj hTop
  unfold directFinalSummaryProgramTime
  rw [← Nat.add_assoc]
  exact direct_final_summary_time_le hJ hInit (direct_final_summary_time_le hJ hClear hSweep)

/-- The summary budget depends only on the cutoff, depth bound, and selector coefficient. -/
noncomputable def directFinalSummaryProgramTimeCoefficient (jStar maxDepth : ℕ) (Cprovider : ℝ) : ℝ :=
  let Csweep := canonicalLeafSummaryTimeCoefficient jStar maxDepth (max (max Cprovider 0 + 1) 30)
  max 7 (max 69 Csweep + 1) + 1

/-- The native selector allowance controls the complete final summary program,
including the mounted root copy and the exact packed-coordinate evaluator. -/
theorem direct_final_summary_program_time_of_selector_le (hcounts : Statements.lem_depir_counts)
    {n J jStar level maxDepth : ℕ} {prepTime rowTime : ℕ → ℕ} {Cprovider : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth)
    (hLookup : leafTerminalSummaryLookupDepth jStar level ≤ J - level * jStar - jStar)
    (hNative : (directSelectorStageTime n J jStar prepTime rowTime level : ℝ) ≤
      (2 : ℝ) ^ (Cprovider * (J : ℝ) ^ (2 * level + 3))) :
    (directFinalSummaryProgramTime (J - level * jStar) jStar level
      (directFinalPackedCoordinateTime n J jStar level prepTime rowTime) : ℝ) ≤
        (2 : ℝ) ^ (directFinalSummaryProgramTimeCoefficient jStar maxDepth Cprovider * (J : ℝ) ^ (2 * level + 3)) := by
  let j := J - level * jStar
  let C := max Cprovider 0
  let P := (J : ℝ) ^ (2 * level + 3)
  let N := targetLength J jStar (level + 1)
  let coords := leafTerminalCoordinateCount jStar (alphabetBits jStar level)
  let genTime := directFinalSummaryGeneratorTime j jStar level
  let providerTime := directFinalMountedProviderTime n J jStar prepTime rowTime level
  let evalTime := directFinalPackedCoordinateTime n J jStar level prepTime rowTime
  have hj : jStar ≤ j := by
    have hs := (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt hLevel)).trans hStage.le
    rw [Nat.succ_mul] at hs
    dsimp only [j]
    omega
  have hTop : j ≤ J := Nat.sub_le ..
  have hJ := hStar.trans (hj.trans hTop)
  have hProvider : (directSelectorStageTime n J jStar prepTime rowTime level : ℝ) ≤ (2 : ℝ) ^ (C * P) :=
    hNative.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  have hMounted : (providerTime : ℝ) ≤ (2 : ℝ) ^ ((C + 1) * P) := by
    simpa only [providerTime, directFinalMountedProviderTime] using
      (direct_final_provider_copy_time_le hJ (le_max_right ..) hProvider)
  have hGen : (genTime : ℝ) ≤ (2 : ℝ) ^ (30 * P) := direct_final_summary_generator_time_le hStar hj hTop
  have hEval : evalTime ≤ (if level = 0 then 5 else 4) +
      (directSelectorUnitTime j jStar genTime (directFinalEntryOracleTime j N providerTime) + 1) := le_rfl
  have hTime := direct_final_summary_sweep_time_mono_lookup (coords := coords) hLookup hEval
  have hSweep : (summaryWordsTime (truncationBlocks j jStar) coords
      (directFinalSummaryPrepareTime j jStar level + evalTime + 4) : ℝ) ≤
      (2 : ℝ) ^ (canonicalLeafSummaryTimeCoefficient jStar maxDepth (max (C + 1) 30) * P) := by
    apply (Nat.cast_le.mpr hTime).trans
    exact direct_final_summary_numeric_sweep_time_le hcounts hStar hStage hLevel hj hTop hMounted hGen
  exact direct_final_summary_program_time_le hStar hj hTop hSweep

end DesignPIR.Lib.RTreeTime
