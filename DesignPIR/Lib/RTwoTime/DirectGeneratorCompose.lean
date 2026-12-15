import DesignPIR.Lib.RTwoTime.DirectEmitterCompose
import DesignPIR.Lib.RTwoTime.DirectEntryStage
import DesignPIR.Lib.RTwoTime.DirectEntryTime

/-! Assemble the concrete direct contribution emitter and its summary generator. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RAddr RamKit Summaries SummariesAlt Tables TwoServers Filter

/-- Build the selected descriptors, then emit the evaluator's exact instruction sequence. -/
def directCanonicalEntryGenerator : Code Basis.standard 64 :=
  .seq directEntryStageCode directEntryTraversalCode

/-- Time for both descriptor construction and traversal on a positive-depth path. -/
def directCanonicalEntryTime (jStar J : ℕ) : ℕ :=
  if jStar < J then
    (8 + directEntryLevelsTime jStar (J - jStar - 1) + 32) +
      (3 * ((J - jStar) + loweringCount jStar (J - jStar)) + 1) *
        (2 * J) ^ (J ^ 2 / 2) * (directEntryWideStepTime J + 2) + 2
  else 0

/-- The concrete generator's budget is exponential in a cubic stage power. -/
theorem directCanonicalEntryTime_le {jStar J : ℕ} (hjStar : 1 ≤ jStar) (hJ : jStar ≤ J) :
    directCanonicalEntryTime jStar J ≤ 2 ^ (30 * J ^ 3) := by
  unfold directCanonicalEntryTime
  split
  · rename_i hPos
    have hJ₁ := hjStar.trans hJ
    apply directEntryTraversalBudget_le_stage_pow (Cstart := 11) (Cstep := 10) (m := 3) hJ₁ hJ
    · have hInit := directEntryLevelsWithOverhead_le_stage_pow (overhead := 42) hJ₁ hPos (by decide)
      omega
    · exact directEntryWideStepWithOverhead_le_stage_pow hJ₁
  · exact Nat.zero_le _

set_option maxHeartbeats 1400000 in
/-- The admitted summary workspace and a canonical trace instantiate the generator. -/
theorem directCanonicalEntryGenerator_ready (jStar : ℕ) :
    DirectEmitterGeneratorReady jStar directCanonicalEntryGenerator (directCanonicalEntryTime jStar) := by
  intro W L J hJ hWidth hChild hBits hDegree T p ws path hBounds
  constructor
  intro x ν u hMem hxBottom hxTop hxOrd hxMask hxTree hxMod hxDest hxFrame hxStream
  let depth := J - jStar
  let trace := (T.construction.label p.1).val
  let stream := entryStream (pathEntryPlan T.construction p.1 ν u.val) 0
  have hStageEq : jStar + depth = J := T.construction.stage_eq
  have hDepth : 0 < depth := Nat.sub_pos_of_lt hJ
  have hChildEq : jStar + (depth - 1) = J - 1 := by omega
  have hDegFit : Fits W (stageFieldDegree J) := hDegree.le.trans_lt Nat.lt_two_pow_self
  have hMem' : DirectGeneratorMemory ws (decodedPathOfTrace depth trace) W (jStar + depth) x.mem := by
    simpa only [hStageEq] using hMem
  have hBounds' : DirectGeneratorBounds W L (jStar + depth) jStar
      (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)).length (directEmitterStreamWords J jStar) ws := by
    simpa only [hStageEq] using hBounds
  obtain ⟨layout, a, haRun, hValid, hStaged, hTop, hRows, hDesc, hFrame, hFrameWords, hStream,
      hStreamWords, haChild, haEnd, haFrame, haRegs, haConstants⟩ :=
    direct_entry_stage_of_trace trace ν hDepth T.valid.1 (T.construction.label p.1).property
      (by rwa [hStageEq]) (by rwa [hStageEq])
      (by rw [hChildEq]; exact hChild.le) (by rw [hStageEq]; exact hDegree.le)
      hxBottom (hxTop.trans hStageEq.symm) hxOrd hxTree hxMod hxDest hMem' hBounds'
  have hLayoutTop : layout.top = J := hTop.trans hStageEq
  have hWords : entryWordsFromLevels layout.rows (a.regs 3) 0 = stream.map EntryInstruction.words := by
    rw [hRows, haRegs 3 (by decide), hxMask, ← entry_mask_eq_finset_position_mask]
    exact entry_words_path_entry_plan T.construction T.valid p.1 ν u.val 0
  have hReady : directEntryReady W layout.top layout.rows (a.regs 3) := by
    rw [hTop, hRows, haRegs 3 (by decide), hxMask]
    exact directEntryReady_of_trace trace ν u.val (by rwa [hStageEq]) (by rwa [hStageEq])
  have hWordCount : 8 * stream.length ≤ directEmitterStreamWords J jStar := by
    simpa only [stream, directEmitterStreamWords, twoSummaryStreamWords, Nat.mul_assoc]
      using twoSummary_stream_words_le T.construction p.1 ν u.val
  have hMaskFit : Fits W (a.regs 3) := by
    rw [haRegs 3 (by decide), hxMask]
    apply (finsetPositionMask_fits u.val).trans_le
    apply Nat.pow_le_pow_right two_pos
    apply le_trans _ hChild.le
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) _
  obtain ⟨y, hyRun, hyEnd, hyStream, hyFrame⟩ := direct_entry_traversal_execBounded hValid
    ((haRegs 1 (by decide)).trans (hxTop.trans hLayoutTop.symm))
    ((haRegs 6 (by decide)).trans (hxDest.trans hDesc.symm)) haEnd haChild
    ((haRegs 7 (by decide)).trans (hxFrame.trans hFrame.symm))
    ((haRegs 8 (by decide)).trans (hxStream.trans hStream.symm)) haConstants hMaskFit hStaged hReady hWords
    (hStreamWords.symm ▸ hWordCount)
  have hIter : entryLevelIterations layout.rows ≤
      (3 * (depth + loweringCount jStar depth) + 1) * (2 * J) ^ (J ^ 2 / 2) := by
    rw [hRows]
    simpa only [depth, hStageEq] using entry_path_generator_iterations_le T.construction T.valid p.1 ν u.val
  have hTime : ExecBounded W L directCanonicalEntryGenerator x y (directCanonicalEntryTime jStar J) := by
    apply (haRun.seq hyRun).mono
    rw [hLayoutTop, directCanonicalEntryTime, ite_eq_left hJ]
    have hMul := Nat.mul_le_mul_right (directEntryWideStepTime J + 2) hIter
    change (8 + directEntryLevelsTime jStar (depth - 1)) +
        (32 + entryLevelIterations layout.rows * (directEntryWideStepTime J + 2) + 2) ≤
      (8 + directEntryLevelsTime jStar (depth - 1) + 32) +
      (3 * (depth + loweringCount jStar depth) + 1) * (2 * J) ^ (J ^ 2 / 2) *
        (directEntryWideStepTime J + 2) + 2
    omega
  have hEnd : ws.stream + 8 * stream.length ≤ ws.stream + directEmitterStreamWords J jStar :=
    Nat.add_le_add_left hWordCount _
  have hKeep (k : ℕ) (hD : OutsideWords ws.descriptors (directEntryDescriptorWords jStar depth) k)
      (hF : OutsideWords ws.frames (directEntryFrameWords jStar depth) k)
      (hS : OutsideWords ws.stream (directEmitterStreamWords J jStar) k) : y.mem k = x.mem k := by
    exact (hyFrame k (by rwa [hFrame, hFrameWords]) (by rwa [hStream, hStreamWords])).trans (haFrame k hD)
  obtain ⟨hScratch, hStack⟩ := hBounds.preserve hKeep
  exact ⟨y, hTime, hStream ▸ hyEnd, hBounds.streamFits.of_le hEnd,
    hEnd.trans hBounds.streamBelow, Or.inr (hEnd.trans hBounds.streamEnd),
    hStream ▸ hyStream, hScratch, hStack⟩

/-- The concrete terminal-weight array has a cubic stage-power allowance. -/
private theorem directCanonicalTerminalWeightsTime_le {J jStar : ℕ}
    (hjStar : 1 ≤ jStar) (hJ : jStar ≤ J) :
    directTerminalWeightsWithEndSteps directDecodedTerminalFunctionalBudget J jStar ≤
      2 ^ (77 * J ^ 3) := by
  have hJ₁ := hjStar.trans hJ
  have hBudget : directDecodedTerminalFunctionalBudget jStar (J - jStar) ≤ 2 ^ (47 * J ^ 1) := by
    calc
      _ ≤ 2 * decodedTerminalFunctionalBudget jStar (J - jStar) :=
        directDecodedTerminalFunctionalBudget_le jStar (J - jStar)
      _ ≤ 2 * 2 ^ (23 * (jStar + (J - jStar) + 1)) :=
        Nat.mul_le_mul_left _ (decodedTerminalFunctionalBudget_le_pow jStar (J - jStar))
      _ = 2 ^ (23 * (J + 1) + 1) := by
        rw [Nat.add_sub_of_le hJ, pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by simp only [pow_one]; omega)
  exact directTerminalWeightsWithEndSteps_le_stage_pow hJ₁ hBudget

/-- The padded direct callback computes one pair by scanning the packed database.
The field and geometry calculations of lem:depir-no-prep-time fit under linear
address admission when the root record is represented across word boundaries. -/
theorem twoDirectEmitterBounds (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    ∃ (r : ℕ) (bank : Fin 64 → Fin r) (emit : Code Basis.standard r)
      (cost : ℕ → ℕ) (K N frontier m : ℕ) (C : ℝ),
      Function.Injective bank ∧
      DirectEmitterWithinAddressBound bank hjStar emit cost K N frontier ∧
      ∀ᶠ n : ℕ in atTop, (cost n + 11 : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m) := by
  exact directEmitterBounds_of_callbacks ε hε hε₁ jStar hjStar hcut
    (Cw := 77) (mw := 3) (Cg := 30) (mg := 3)
    directPairDecodeCode_execBounded directTerminalEvaluatorReady
    (directCanonicalEntryGenerator_ready jStar)
    (fun _ hJ => directCanonicalTerminalWeightsTime_le hjStar hJ)
    (fun _ hJ => directCanonicalEntryTime_le hjStar hJ)

end DesignPIR.Lib.RTwoTime
