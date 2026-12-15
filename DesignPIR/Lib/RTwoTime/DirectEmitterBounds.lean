import DesignPIR.Lib.RTwoTime.DirectPairDecode
import DesignPIR.Lib.RTwoTime.DirectSummaryPrepare
import DesignPIR.Lib.RTwoTime.DirectTail
import DesignPIR.Lib.RTwoTime.DirectTerminalArray
import DesignPIR.Lib.RTwoTime.DirectWidth

/-! Quantitative bounds for the widened direct server. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RAddr RamKit Summaries SummariesAlt Tables TwoServers

open private directPairWorkBase pair_suffix_size from DesignPIR.Lib.RTwoTime.DirectPairDecode
open private directHeader_le scannedPairs_le_twice from DesignPIR.Lib.RTwoTime.DirectTail

open private one_le_stage_cube stage_le_cube stageBound_const stageBound_mul stageBound_mono stageBound_add
  modulusTable_time_le_stage_pow
  from DesignPIR.Lib.TwoServers.SummaryBounds

set_option autoImplicit false

/-- Allocate the original summary and terminal workspace after the extra root words. -/
def directEmitterWorkspaceEnd (H J jStar : ℕ) : ℕ :=
  twoSummaryWorkspaceEnd J jStar
    (twoTerminalWeightsEnd (H + rootMaskSuffixSize jStar (J - jStar)) J jStar)

/-- Reuse terminal scratch for the decoder's temporary child geometry. -/
theorem directPairDecodeEnd_le_terminalWeightsEnd {H J jStar : ℕ} (hJ : jStar < J) :
    directPairDecodeEnd H J jStar ≤
      twoTerminalWeightsEnd (H + rootMaskSuffixSize jStar (J - jStar)) J jStar := by
  have hChild : jStar + (J - jStar - 1) + 1 = J := by omega
  have hGeometry : emitPathGeometryWords jStar (J - jStar - 1) = 2 ^ J := by
    rw [emitPathGeometryWords_eq, lagrangeWidth, hChild,
      Nat.sub_add_cancel (Nat.two_pow_pos J)]
  have hCapacity : 2 ^ J ≤ terminalArithmeticCapacity J := by
    unfold terminalArithmeticCapacity
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ J) (show 1 ≤ 4 * (J + 1) by omega)
  unfold directPairDecodeEnd directPairWorkBase directPairGeometryBase widePathGeometryWorkWords
    twoTerminalWeightsEnd twoTerminalWeightsBase
    twoTerminalModulusBase twoPrepGeometryEnd twoPrepAncestryBase twoPrepGeometryBase
    twoPathEnd twoPathStack twoPathRoot
  rw [hGeometry]
  omega

/-- Decoding stays inside the direct emitter's final workspace endpoint. -/
theorem directPairDecodeEnd_le_workspaceEnd {H J jStar : ℕ} (hJ : jStar < J) :
    directPairDecodeEnd H J jStar ≤ directEmitterWorkspaceEnd H J jStar :=
  (directPairDecodeEnd_le_terminalWeightsEnd hJ).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

/-- Exclusive end of the packed answer buffer and start of the direct workspace. -/
def directEmitterHeaderEnd (W n jStar : ℕ) : ℕ :=
  serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength (firstTreeStage n))

/-- The direct decoder, summary workspace, and packed scan fit below one linear frontier. -/
structure DirectEmitterDimensions (W n jStar : ℕ) : Prop where
  positive : 0 < W
  databaseFits : Fits W n
  childWidth : ∀ j < firstTreeStage n, lagrangeWidth j < W
  rootWidth : lagrangeWidth (firstTreeStage n) ≤ 2 * W
  degree : stageFieldDegree (firstTreeStage n) < W
  summaryWidth : summaryLength jStar 2 ≤ W
  terminalTable : terminalTableSize jStar ≤ W
  scanFits : Fits W (scannedPairs (firstTreeStage n) jStar)
  rankFits : Fits W (2 * (lagrangeWidth (firstTreeStage n) + 1) *
    TwoClient.tableLength (lagrangeWidth (firstTreeStage n)) (firstTreeStage n))
  headerFits : Fits W (serverOutputHeader true W n jStar)
  headerBelow : serverOutputHeader true W n jStar ≤ 5 * n
  decodeFits : Fits W (directPairDecodeEnd (directEmitterHeaderEnd W n jStar) (firstTreeStage n) jStar)
  decodeBelow : directPairDecodeEnd (directEmitterHeaderEnd W n jStar) (firstTreeStage n) jStar ≤ 5 * n
  workspaceFits : Fits W (directEmitterWorkspaceEnd (directEmitterHeaderEnd W n jStar) (firstTreeStage n) jStar)
  workspaceBelow : directEmitterWorkspaceEnd (directEmitterHeaderEnd W n jStar) (firstTreeStage n) jStar ≤ 5 * n

/-- Address admission alone supplies all widths and addresses of the padded direct emitter. -/
theorem eventually_directEmitterDimensions {ε : ℝ} {jStar : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hjStar : 1 ≤ jStar)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    ∀ᶠ n : ℕ in atTop, ∀ _hJ : jStar < firstTreeStage n, ∀ W,
      n + 5 * n ≤ 2 ^ W → DirectEmitterDimensions W n jStar := by
  let fixed := max (summaryLength jStar 2) (terminalTableSize jStar)
  filter_upwards [eventually_direct_word_widths fixed, eventually_two_client_dimensions_le,
    eventually_twoSummary_direct_workspace_end_le jStar, eventually_twoSummary_total_exponent_le_log,
    eventually_ge_atTop (4 : ℕ)] with n hWidths hClient hWorkspace hExp hn
  intro hJ W hAdmission
  let J := firstTreeStage n
  let H := directEmitterHeaderEnd W n jStar
  have hJ₁ : 1 ≤ J := hjStar.trans hJ.le
  have hN₂ : 2 ≤ n := by omega
  have hFit {a : ℕ} (h : a ≤ 5 * n) : Fits W a :=
    fits_of_address_admission hAdmission (by omega)
  obtain ⟨hChild, hRoot, hField, hFixed⟩ := hWidths W (5 * n) (by omega) hAdmission
  have hPos := Nat.zero_lt_of_lt hField
  have hH : H ≤ 4 + TwoClient.queryLength J + n + TwoClient.answerLength J :=
    directHeader_le hPos
  obtain ⟨_, hRank⟩ := hClient
  change 2 * (lagrangeWidth J + 1) * (TwoClient.queryLength J + TwoClient.answerLength J) ≤ n at hRank
  have hComm : TwoClient.queryLength J + TwoClient.answerLength J ≤ n := by
    have h := Nat.mul_le_mul_right (TwoClient.queryLength J + TwoClient.answerLength J)
      (show 1 ≤ 2 * (lagrangeWidth J + 1) by omega)
    simpa only [Nat.one_mul] using h.trans hRank
  have hRank' : 2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J ≤ n := by
    change 2 * (lagrangeWidth J + 1) * TwoClient.answerLength J ≤ n
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans hRank
  have hSuffix : rootMaskSuffixSize jStar (J - jStar) ≤ n := by
    rw [pair_suffix_size hJ]
    have hStage : J ≤ J ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hJ₁ (show 1 ≤ 3 by decide)
    change 64 * J ^ 3 + 4 ≤ Nat.log 2 n at hExp
    exact (show 2 + 3 * (J - 1) ≤ Nat.log 2 n by omega).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_log_le_self _ (by omega)))
  have hWorkspace' : directEmitterWorkspaceEnd H J jStar ≤ 5 * n := by
    have hEnd := hWorkspace (H + rootMaskSuffixSize jStar (J - jStar))
    change directEmitterWorkspaceEnd H J jStar ≤ H + rootMaskSuffixSize jStar (J - jStar) + n at hEnd
    exact hEnd.trans (by omega)
  have hDecode : directPairDecodeEnd H J jStar ≤ 5 * n :=
    (directPairDecodeEnd_le_workspaceEnd hJ).trans hWorkspace'
  have hHeader : serverOutputHeader true W n jStar ≤ 5 * n := by
    have : serverOutputHeader true W n jStar ≤ H := by
      unfold H directEmitterHeaderEnd
      omega
    omega
  have hScan := scannedPairs_le_twice hN₂ hJ.le hε.le hε₁ hcut
  exact
    { positive := hPos
      databaseFits := hFit (by omega)
      childWidth := hChild
      rootWidth := hRoot.le
      degree := hField
      summaryWidth := (le_max_left _ _ : summaryLength jStar 2 ≤ fixed).trans hFixed.le
      terminalTable := (le_max_right _ _ : terminalTableSize jStar ≤ fixed).trans hFixed.le
      scanFits := hFit (hScan.trans (by omega))
      rankFits := hFit (hRank'.trans (by omega))
      headerFits := hFit hHeader
      headerBelow := hHeader
      decodeFits := hFit hDecode
      decodeBelow := hDecode
      workspaceFits := hFit hWorkspace'
      workspaceBelow := hWorkspace' }


/-- The two-word decoder and ranker fit the stage-power budget used by the legacy summary bound. -/
theorem directPairDecodeSteps_le_stage_pow {J jStar : ℕ}
    (hJ : 1 ≤ J) (hStage : jStar ≤ J) :
    directPairDecodeSteps J jStar ≤ 2 ^ (24 * J ^ 3) := by
  have hCube := one_le_stage_cube hJ
  have hLin := stage_le_cube hJ
  have hDepth : J - jStar + 2 ≤ 2 ^ (2 * J ^ 3) :=
    (show J - jStar + 2 ≤ J + 2 by omega).trans
      ((Nat.lt_two_pow_self (n := J + 1)).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  have hSquare : (J + 1) ^ 2 ≤ 2 ^ (2 * J ^ 3) := by
    refine (Nat.pow_le_pow_left (show J + 1 ≤ 2 ^ J from Nat.lt_two_pow_self) 2).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hWidth (j : ℕ) (hj : j ≤ J) : lagrangeWidth j + 1 ≤ 2 ^ (2 * J ^ 3) := by
    rw [lagrangeWidth, Nat.sub_add_cancel Nat.one_le_two_pow]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hParse : wideReadPathTime jStar (J - jStar) ≤ 2 ^ (15 * J ^ 3) := by
    apply (wideReadPathTime_le jStar (J - jStar)).trans
    rw [Nat.add_sub_of_le hStage]
    have h500 := stageBound_const hJ (show 500 ≤ 2 ^ 9 by decide)
    exact stageBound_mul hDepth (stageBound_mul (stageBound_mul h500 hSquare) (hWidth J le_rfl))
  let d := J - jStar - 1
  have hCount : 2 ^ d ≤ 2 ^ (2 * J ^ 3) :=
    Nat.pow_le_pow_right two_pos (by dsimp only [d]; omega)
  have hCountSq : (2 ^ d) ^ 2 ≤ 2 ^ (4 * J ^ 3) := by
    rw [show 4 * J ^ 3 = (2 * J ^ 3) * 2 by ring, pow_mul]
    exact Nat.pow_le_pow_left hCount 2
  have hWidthCut : lagrangeWidth jStar ≤ 2 ^ (2 * J ^ 3) :=
    (Nat.le_succ _).trans (hWidth jStar hStage)
  have hGeometryCap : 97 + 13 * lagrangeWidth jStar ≤ 2 ^ (8 * J ^ 3) :=
    stageBound_add hJ (stageBound_const hJ (show 97 ≤ 2 ^ 7 by decide))
      (stageBound_mono
        (stageBound_mul (stageBound_const hJ (show 13 ≤ 2 ^ 4 by decide)) hWidthCut)
        (by decide))
  have hChildGeometry : emitPathGeometryBudget jStar d ≤ 2 ^ (12 * J ^ 3) := by
    have h := emitPathGeometryBudget_le_blocks (J - 1) jStar
    change emitPathGeometryBudget jStar (J - 1 - jStar) ≤
      (97 + 13 * lagrangeWidth jStar) * (2 ^ (J - 1 - jStar)) ^ 2 at h
    rw [show J - 1 - jStar = d by dsimp only [d]; omega] at h
    exact h.trans (stageBound_mul hGeometryCap hCountSq)
  have hWrites : 8 * 2 ^ d + 23 * (2 ^ d * lagrangeWidth jStar) ≤ 2 ^ (10 * J ^ 3) :=
    stageBound_add hJ
      (stageBound_mono (stageBound_mul (stageBound_const hJ (show 8 ≤ 2 ^ 3 by decide)) hCount)
        (by decide))
      (stageBound_mul (stageBound_const hJ (show 23 ≤ 2 ^ 5 by decide))
        (stageBound_mul hCount hWidthCut))
  have hGeometry : widePathGeometryTime jStar (J - jStar) ≤ 2 ^ (15 * J ^ 3) := by
    change 200 + 2 * (emitPathGeometryBudget jStar d + 8 * 2 ^ d + 23 * (2 ^ d * lagrangeWidth jStar)) ≤ _
    rw [Nat.add_assoc (emitPathGeometryBudget jStar d)]
    exact stageBound_add hJ (stageBound_const hJ (show 200 ≤ 2 ^ 14 by decide))
      (stageBound_mul (stageBound_const hJ (show 2 ≤ 2 ^ 1 by decide))
        (stageBound_add hJ hChildGeometry (stageBound_mono hWrites (by decide))))
  have hShared : 35 * lagrangeWidth J ≤ 2 ^ (15 * J ^ 3) :=
    stageBound_mono (stageBound_mul (stageBound_const hJ (show 35 ≤ 2 ^ 6 by decide))
      ((Nat.le_succ _).trans (hWidth J le_rfl))) (by decide)
  have hRank : wideAnswerCoordinateSteps (lagrangeWidth J) J ≤ 2 ^ (15 * J ^ 3) :=
    (wideAnswerCoordinateSteps_le_stage_pow J).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hFixed := stageBound_const hJ (show 100 ≤ 2 ^ 15 by decide)
  apply le_trans _ (Nat.pow_le_pow_right two_pos (show 15 * J ^ 3 + 3 ≤ 24 * J ^ 3 by omega))
  rw [pow_add]
  change _ ≤ 2 ^ (15 * J ^ 3) * 8
  unfold directPairDecodeSteps
  omega

/-- Repeating a bounded terminal evaluation over all terminals preserves a stage-power allowance. -/
theorem directTerminalWeightsWithEndSteps_le_stage_pow {J jStar C m : ℕ}
    {evalBudget : ℕ → ℕ → ℕ} (hJ : 1 ≤ J)
    (hEval : evalBudget jStar (J - jStar) ≤ 2 ^ (C * J ^ m)) :
    directTerminalWeightsWithEndSteps evalBudget J jStar ≤ 2 ^ ((C + 30) * J ^ max 3 m) := by
  let p := J ^ max 3 m
  let e := (C + 26) * p
  have hp : 1 ≤ p := Nat.one_le_pow _ _ hJ
  have hCube : J ^ 3 ≤ p := Nat.pow_le_pow_right hJ (le_max_left _ _)
  have hCount : 2 ^ (J - jStar) ≤ 2 ^ p :=
    Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans ((stage_le_cube hJ).trans hCube))
  have hEval' : evalBudget jStar (J - jStar) ≤ 2 ^ e :=
    hEval.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul
      (Nat.le_add_right _ _) (Nat.pow_le_pow_right hJ (le_max_right _ _))))
  have hE : 26 * J ^ 3 ≤ e := Nat.mul_le_mul (Nat.le_add_left _ _) hCube
  have hMod := (modulusTable_time_le_stage_pow hJ).trans (Nat.pow_le_pow_right two_pos hE)
  have hSmall := (stageBound_const hJ (show 35 ≤ 2 ^ 26 by decide)).trans
    (Nat.pow_le_pow_right two_pos hE)
  have hArray : 2 ^ (J - jStar) * (evalBudget jStar (J - jStar) + 10) ≤ 2 ^ (e + p + 1) := by
    calc
      _ ≤ 2 ^ p * (2 ^ e * 2) := Nat.mul_le_mul hCount (by omega)
      _ = _ := by rw [pow_succ, ← Nat.mul_assoc, ← pow_add, Nat.add_comm p e]
  have hE' : 2 ^ e ≤ 2 ^ (e + p + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hExp : e + p + 1 + 2 ≤ (C + 30) * p := by
    rw [show (C + 30) * p = e + 4 * p by dsimp only [e]; ring]
    omega
  apply le_trans _ (Nat.pow_le_pow_right two_pos hExp)
  rw [pow_add]
  change _ ≤ 2 ^ (e + p + 1) * 4
  unfold directTerminalWeightsWithEndSteps directTerminalWeightsSteps directTerminalWeightArrayBudget
  have := hMod.trans hE'
  have := hSmall.trans hE'
  omega

/-- Per-pair allowance before installing the database scan arguments. -/
def directEmitterPrepareTime (J jStar weightTime evalTime : ℕ) : ℕ :=
  directPairDecodeSteps J jStar +
    (weightTime + (31 + (wideSummaryMemoryTime J + (2 + directSummaryTime J jStar evalTime))) + 8)

/-- Stage-power bounds for the weights and entry evaluator bound the entire preparation. -/
theorem directEmitterPrepareTime_le_stage_pow {J jStar weightTime evalTime Cw mw Ce me : ℕ}
    (hCut : 1 ≤ jStar) (hStage : jStar ≤ J)
    (hWeight : weightTime ≤ 2 ^ (Cw * J ^ mw)) (hEval : evalTime ≤ 2 ^ (Ce * J ^ me)) :
    directEmitterPrepareTime J jStar weightTime evalTime ≤
      2 ^ ((max Cw (Ce + 73) + 1) * J ^ max mw (max 3 me)) := by
  let m := max mw (max 3 me)
  let C := max Cw (Ce + 73)
  let e := C * J ^ m
  have hJ := hCut.trans hStage
  have hRank := directPairDecodeSteps_le_stage_pow hJ hStage
  have hLegacy := wideSummary_time_from_generator_bound hCut hStage hRank hEval
  have hSummary := directSummary_time_le_twoSummaryTime (evalTime := evalTime) hCut hStage
  have hBase : directPairDecodeSteps J jStar +
      (31 + (wideSummaryMemoryTime J + (2 + directSummaryTime J jStar evalTime))) + 8 ≤
      2 ^ ((Ce + 73) * J ^ max 3 me) := by
    change directPairDecodeSteps J jStar +
      (31 + (wideSummaryMemoryTime J + twoSummaryTime J jStar evalTime)) +
      (9 * truncationBlocks J jStar + 23) + 64 ≤ _ at hLegacy
    omega
  have hBase' : directPairDecodeSteps J jStar +
      (31 + (wideSummaryMemoryTime J + (2 + directSummaryTime J jStar evalTime))) + 8 ≤ 2 ^ e :=
    hBase.trans (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hJ (le_max_right _ _))))
  have hWeight' : weightTime ≤ 2 ^ e :=
    hWeight.trans (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hJ (le_max_left _ _))))
  have hPow : 1 ≤ J ^ m := Nat.one_le_pow _ _ hJ
  have hExp : e + 1 ≤ (C + 1) * J ^ m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hPow _
  apply le_trans _ (Nat.pow_le_pow_right two_pos hExp)
  rw [pow_succ]
  unfold directEmitterPrepareTime
  omega

/-- The preparation allowance has the form required by the direct array contribution bound. -/
theorem eventually_directEmitterPrepareTime_le {jStar Cw mw Ce me : ℕ}
    (hCut : 1 ≤ jStar) {weightTime evalTime : ℕ → ℕ}
    (hWeight : ∀ J ≥ jStar, weightTime J ≤ 2 ^ (Cw * J ^ mw))
    (hEval : ∀ J ≥ jStar, evalTime J ≤ 2 ^ (Ce * J ^ me)) :
    ∀ᶠ n : ℕ in atTop,
      let J := firstTreeStage n
      (directEmitterPrepareTime J jStar (weightTime J) (evalTime J) : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (((max Cw (Ce + 73) + 1 : ℕ) : ℝ) * (J : ℝ) ^ max mw (max 3 me)) := by
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar,
    eventually_ge_atTop (1 : ℕ)] with n hStage hn
  let J := firstTreeStage n
  let C := max Cw (Ce + 73) + 1
  let m := max mw (max 3 me)
  have hTime := directEmitterPrepareTime_le_stage_pow hCut hStage
    (hWeight J hStage) (hEval J hStage)
  change (directEmitterPrepareTime J jStar (weightTime J) (evalTime J) : ℝ) ≤
    (n : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (J : ℝ) ^ m)
  rw [show (C : ℝ) * (J : ℝ) ^ m = ((C * J ^ m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hTime' : (directEmitterPrepareTime J jStar (weightTime J) (evalTime J) : ℝ) ≤
      (2 : ℝ) ^ (C * J ^ m) := by exact_mod_cast hTime
  exact hTime'.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn))

/-- The same allowance bounds the full contribution, including the bounded database scan. -/
theorem eventually_directEmitterContributionCost_bound {jStar Cw mw Ce me : ℕ}
    (hCut : 1 ≤ jStar) {weightTime evalTime : ℕ → ℕ}
    (hWeight : ∀ J ≥ jStar, weightTime J ≤ 2 ^ (Cw * J ^ mw))
    (hEval : ∀ J ≥ jStar, evalTime J ≤ 2 ^ (Ce * J ^ me)) :
    ∃ (m : ℕ) (C : ℝ), ∀ᶠ n : ℕ in atTop,
      (directPreparedCost jStar (fun k =>
        let J := firstTreeStage k
        directEmitterPrepareTime J jStar (weightTime J) (evalTime J) + 9) n + 11 : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m) :=
  eventually_wideDirectArrayContributionCost_bound jStar _
    (eventually_directEmitterPrepareTime_le hCut hWeight hEval)

end DesignPIR.Lib.RTwoTime
