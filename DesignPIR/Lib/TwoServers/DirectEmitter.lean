import DesignPIR.Lib.TwoServers.WideDirectPrepare
import DesignPIR.Lib.TwoServers.CanonicalWideDirect
import DesignPIR.Lib.TwoMain.ServerWidths

/-! # Uniform bounds for the direct server's array preparation -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit Summaries SummariesAlt Tables

def canonicalDirectPrepareTime (n jStar : ℕ) : ℕ :=
  let J := firstTreeStage n
  wideDirectPrepareTime J jStar (entryGeneratorCost jStar (J - jStar))

private theorem directHeader_le {W n jStar : ℕ} (hW : 0 < W) :
    serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength (firstTreeStage n)) ≤
      4 + TwoClient.queryLength (firstTreeStage n) + n + TwoClient.answerLength (firstTreeStage n) := by
  have hq := packed_word_count_le hW (TwoClient.queryLength (firstTreeStage n))
  have hd := packed_word_count_le hW n
  have ha := packed_word_count_le hW (TwoClient.answerLength (firstTreeStage n))
  unfold serverOutputHeader serverPayloadBase payloadLength
  simp only [↓reduceIte]
  omega

private theorem directClientLengths_le {n : ℕ}
    (hExp : 64 * (firstTreeStage n) ^ 3 + 4 ≤ Nat.log 2 n) (hn : 2 ≤ n)
    (hJ : 1 ≤ firstTreeStage n) :
    TwoClient.queryLength (firstTreeStage n) + TwoClient.answerLength (firstTreeStage n) ≤ n := by
  let J := firstTreeStage n
  have hSq : J ^ 2 ≤ J ^ 3 := Nat.pow_le_pow_right hJ (by decide)
  have hComm : TwoClient.queryLength J + TwoClient.answerLength J ≤
      2 ^ ((J ^ 3 + J ^ 2) / 2 + 3) := by
    rw [TwoClient.queryLength, TwoClient.answerLength, TwoClient.table_length_eq_cost,
      TwoClient.table_length_eq_cost]
    exact Lagrange.communication_le J
  change 64 * J ^ 3 + 4 ≤ Nat.log 2 n at hExp
  exact hComm.trans <| (Nat.pow_le_pow_right two_pos (by omega)).trans <|
    Nat.pow_log_le_self _ (by omega)

set_option maxHeartbeats 2100000 in
theorem canonicalWideDirectArrays (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) :
    ∃ k n₀, CanonicalWideDirectArrays twoServerBank truncation jStar hjStar
      (wideDirectPrepareCode jStar) (fun n => canonicalDirectPrepareTime n jStar) k n₀ 5 := by
  let kset := max 3 (storageStride jStar + 1) + 3
  let K := max (max 5 kset) (summaryLength jStar 2)
  obtain ⟨N, hN, hset⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp eventually_twoSummary_total_exponent_le_log
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_twoSummary_direct_workspace_end_le jStar)
  refine ⟨K + 1, max N (max N₁ N₂), ?_⟩
  intro n hn hJ W hW
  let J := firstTreeStage n
  let W₀ := logWidth K n
  let T := TwoBuild.canonicalTruncation truncation hjStar hJ
  let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
  let base := twoTerminalWeightsEnd H J jStar
  let last := twoSummaryWorkspaceEnd J jStar base
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn2 := hN.trans hnN
  have hJ1 : 1 ≤ J := hjStar.trans hJ.le
  have hW₁ : W₀ + 1 ≤ W := by
    apply le_trans _ hW
    change logWidth K n + 1 ≤ logWidth (K + 1) n
    unfold logWidth
    rw [Nat.add_mul]
    omega
  have hWW : W₀ ≤ W := by omega
  have hKset : kset ≤ K := (le_max_right 5 kset).trans (le_max_left _ _)
  obtain ⟨hWPos, hsize₀, hscan₀, hAddress₀, _⟩ :=
    hset n hnN true (W := W₀) (logWidth_mono hKset le_rfl)
  have hWpos : 0 < W := hWPos.trans_le hWW
  have hHle : H ≤ 4 + TwoClient.queryLength J + n + TwoClient.answerLength J := directHeader_le hWpos
  have hH : Fits W₀ H := hAddress₀.of_le hHle
  have hNFit : Fits W₀ n := hsize₀.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hLast : last ≤ H + n := hN₂ n hnN₂ H
  have hFit : Fits W last := by
    apply Fits.of_le _ hLast
    apply Fits.mono _ hW₁
    unfold Fits at hH hNFit ⊢
    rw [pow_succ]
    omega
  have hBelow : last ≤ 5 * n := by
    have hComm : TwoClient.queryLength J + TwoClient.answerLength J ≤ n :=
      directClientLengths_le (hN₁ n hnN₁) hn2 hJ1
    omega
  have hStack : twoPathStack H J jStar ≤ base := by
    dsimp only [base, twoTerminalWeightsEnd, twoTerminalWeightsBase, twoTerminalModulusBase,
      twoPrepGeometryEnd, twoPrepAncestryBase, twoPrepGeometryBase, twoPathEnd]
    omega
  have hTree : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ base :=
    (twoPathRoot_workspace_le_stack (J := J) hJ.le).trans hStack
  have hBaseLast : base ≤ last := by
    dsimp only [last, twoSummaryWorkspaceEnd]
    omega
  have hHLast : H ≤ last := (Nat.le_succ H).trans <|
    (Nat.le_add_right _ _).trans (hTree.trans hBaseLast)
  have hAns : serverOutputHeader true W n jStar + 1 +
      packedWordCount W (Fintype.card (TwoBuild.AnswerCoord J)) ≤ 5 * n := by
    rw [← TwoClient.answer_length_eq_card]
    exact hHLast.trans hBelow
  refine ⟨hAns, fun b db q => ?_⟩
  obtain ⟨hDegree, hWidth⟩ := prepDecoder_width hn2
    ((logWidth_mono ((le_max_left 5 kset).trans (le_max_left _ _)) le_rfl).trans hWW)
  have hSummary : summaryLength jStar 2 ≤ W :=
    (le_max_right _ _ : summaryLength jStar 2 ≤ K).trans
      ((Nat.le_mul_of_pos_right K (Nat.succ_pos _)).trans hWW)
  have hScan : Fits W (scannedPairs J jStar) := (hscan₀.of_le (le_max_right _ _)).mono hWW
  have hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J) := by
    apply (hsize₀.mono hWW).of_le
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    apply Nat.mul_le_mul_left
    exact Nat.le_add_left _ _
  have hGen := twoSummaryGeneratorBounds_of_workspace
    (tree := twoPathRoot H) (positions := twoPrepGeometryBase H J jStar + truncationBlocks J jStar)
    hjStar hJ.le hWidth hDegree hTree hFit hBelow
  exact wideDirectPrepareCode_spec hjStar hJ T b db q hWidth hDegree hSummary hScan hCoord
    hFit hBelow (fun p => twoSummaryGeneratorSpec_of_bounds T p.1 hGen)

private theorem directTerminalTime_le {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    wideTerminalWeightsWithEndSteps J jStar ≤ 2 ^ (34 * J ^ 3) := by
  let d := truncationBlocks J jStar
  let p := 2 ^ jStar
  have hJC : J ≤ J ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right hJ (show 1 ≤ 3 by decide)
  have hd : d ≤ 2 ^ J := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have hp : p ≤ 2 ^ J := Nat.pow_le_pow_right two_pos hj
  have h9 : p ^ 9 * d ^ 9 ≤ 2 ^ (18 * J) := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left hp 9) (Nat.pow_le_pow_left hd 9)).trans ?_
    rw [← pow_mul, ← pow_add, show J * 9 + J * 9 = 18 * J by omega]
  have h8 : p ^ 8 * d ^ 8 ≤ 2 ^ (18 * J) := by
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos _) (show 8 ≤ 9 by decide))
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (show 8 ≤ 9 by decide))).trans h9
  have hPow : 2 ^ (14 + 18 * J) ≤ 2 ^ (32 * J ^ 3) := Nat.pow_le_pow_right two_pos (by omega)
  have hM : modulusTableTime (stageFieldDegree J) ≤ 2 ^ (32 * J ^ 3) := by
    apply (modulusTableTime_le_blocks J jStar hj).trans
    change 10300 * p ^ 9 * d ^ 9 ≤ _
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul (show 10300 ≤ 2 ^ 14 by decide) h9).trans (by rw [← pow_add]; exact hPow)
  have hT : terminalWeightArrayBudget jStar (J - jStar) ≤ 2 ^ (32 * J ^ 3) := by
    apply (terminalWeightArraySteps_le_blocks J jStar hj).trans
    change 12019 * p ^ 8 * d ^ 8 ≤ _
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul (show 12019 ≤ 2 ^ 14 by decide) h8).trans (by rw [← pow_add]; exact hPow)
  have hC : 31 ≤ 2 ^ (32 * J ^ 3) :=
    (show 31 ≤ 2 ^ 5 by decide).trans (Nat.pow_le_pow_right two_pos (by omega))
  unfold wideTerminalWeightsWithEndSteps wideTerminalWeightsSteps
  apply le_trans _ (Nat.pow_le_pow_right two_pos (show 32 * J ^ 3 + 2 ≤ 34 * J ^ 3 by omega))
  rw [pow_add (2 : ℕ) (32 * J ^ 3) 2]
  change _ ≤ 2 ^ (32 * J ^ 3) * 4
  omega

/-- The terminal arithmetic and common summary computation each fit a stage exponential. -/
theorem eventually_canonicalDirectPrepareTime_le {jStar : ℕ} (hjStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop, (canonicalDirectPrepareTime n jStar : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ (93 * (firstTreeStage n : ℝ) ^ 3) := by
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar,
    eventually_ge_atTop (1 : ℕ)] with n hJ hn
  let J := firstTreeStage n
  have hJ1 : 1 ≤ J := hjStar.trans hJ
  have hRank := widePairRankSteps_le_stage_pow hJ1 hJ
  have hGen := twoSummary_generator_cost_le hJ1 hJ
  have hBound := wideSummary_time_from_generator_bound (J := J) hjStar hJ hRank hGen
  change widePairRankSteps J jStar + wideSummaryTime J jStar (entryGeneratorCost jStar (J - jStar)) +
      (9 * truncationBlocks J jStar + 23) + 64 ≤ 2 ^ (91 * J ^ 3) at hBound
  have hSummary : widePairRankSteps J jStar +
      wideSummaryTime J jStar (entryGeneratorCost jStar (J - jStar)) + 3 ≤ 2 ^ (91 * J ^ 3) := by
    omega
  have hTerminal := (directTerminalTime_le hJ1 hJ).trans (Nat.pow_le_pow_right two_pos (by omega) :
    2 ^ (34 * J ^ 3) ≤ 2 ^ (91 * J ^ 3))
  have hCube : 1 ≤ J ^ 3 := Nat.one_le_pow _ _ hJ1
  have hNat : canonicalDirectPrepareTime n jStar ≤ 2 ^ (93 * J ^ 3) := by
    change widePairRankSteps J jStar + (wideTerminalWeightsWithEndSteps J jStar +
      (wideSummaryTime J jStar (entryGeneratorCost jStar (J - jStar)) + 1) + 2) ≤ _
    apply le_trans _ (Nat.pow_le_pow_right two_pos (show 91 * J ^ 3 + 2 ≤ 93 * J ^ 3 by omega))
    rw [pow_add (2 : ℕ) (91 * J ^ 3) 2]
    change _ ≤ 2 ^ (91 * J ^ 3) * 4
    omega
  rw [show (93 : ℝ) * (firstTreeStage n : ℝ) ^ 3 = ((93 * J ^ 3 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hReal : (canonicalDirectPrepareTime n jStar : ℝ) ≤ (2 : ℝ) ^ (93 * J ^ 3) := by exact_mod_cast hNat
  exact hReal.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn))

end DesignPIR.Lib.TwoServers
