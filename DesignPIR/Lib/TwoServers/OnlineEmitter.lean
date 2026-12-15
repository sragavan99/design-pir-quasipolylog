import DesignPIR.Lib.TwoServers.WideOnlinePrepare
import DesignPIR.Lib.TwoMain.ServerWidths

/-! # Width-uniform execution and time of the online server callback -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit Summaries SummariesAlt Tables

/-- The online callback cost depends on the stage and cutoff, independently of word width. -/
def canonicalOnlineContributionTime (n jStar : ℕ) : ℕ :=
  let J := firstTreeStage n
  wideOnlineContributionTime J jStar (entryGeneratorCost jStar (J - jStar))

set_option maxHeartbeats 1600000 in
theorem canonicalWideOnlineEmitter (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) :
    ∃ k n₀, CanonicalWideOnlineEmitter twoServerBank truncation jStar hjStar
      (wideOnlineContributionCode jStar) (fun n => canonicalOnlineContributionTime n jStar) k n₀ := by
  let kset := max 3 (storageStride jStar + 1) + 3
  let K := max 5 kset
  let A := 16 + 9 * 2 ^ jStar
  obtain ⟨N, hN, hset⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_prepDecoder_polynomial_le_region jStar A 2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_twoSummary_workspace_end_le jStar)
  refine ⟨K + 2, max N (max N₁ N₂), ?_⟩
  intro n hn hJ W hW b db q
  let J := firstTreeStage n
  let W₀ := logWidth K n
  let T := TwoBuild.canonicalTruncation truncation hjStar hJ
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hJ T)
  let H := serverOutputHeader false W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
  let base := twoPrepGeometryEnd H J jStar
  let endAddr := twoSummaryWorkspaceEnd J jStar base
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 ≤ n := hN.trans hnN
  have hwPlus : W₀ + 2 ≤ W := by
    apply le_trans _ hW
    change logWidth K n + 2 ≤ logWidth (K + 2) n
    unfold logWidth
    rw [Nat.add_mul]
    omega
  have hww : W₀ ≤ W := by omega
  obtain ⟨hwPos, hsize₀, hscan₀, hAddr₀, _⟩ := hset n hnN false (W := W₀)
    (logWidth_mono (le_max_right 5 kset) le_rfl)
  change Fits W₀ (4 + TwoClient.queryLength J + payloadLength false n jStar + TwoClient.answerLength J) at hAddr₀
  have hH : Fits W₀ H := by
    apply hAddr₀.of_le
    have hWpos : 0 < W := hwPos.trans_le hww
    have hq := packed_word_count_le hWpos (TwoClient.queryLength J)
    have hd := packed_word_count_le hWpos (payloadLength false n jStar)
    have ha := packed_word_count_le hWpos (TwoClient.answerLength J)
    dsimp [H, serverOutputHeader, serverPayloadBase, J] at *
    omega
  have hD : Fits W₀ (payloadLength false n jStar) := hAddr₀.of_le (by omega)
  have hfN : Fits W₀ n := hsize₀.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hBase : base ≤ H + payloadLength false n jStar :=
    (twoPrepGeometryEnd_le H J jStar hJ.le).trans (Nat.add_le_add_left
      ((hN₁ n hnN₁).trans (prepRegionBits_le_payload n jStar)) H)
  have hEndLe : endAddr ≤ H + payloadLength false n jStar + n :=
    (hN₂ n hnN₂ base).trans (Nat.add_le_add_right hBase _)
  have hFit : Fits W endAddr := by
    apply Fits.of_le _ hEndLe
    apply Fits.mono _ hwPlus
    unfold Fits at hH hD hfN ⊢
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
    omega
  obtain ⟨hDegree, hWidth⟩ := prepDecoder_width hn2
    ((logWidth_mono (le_max_left 5 kset) le_rfl).trans hww)
  have hSummary : summaryLength jStar 2 ≤ W := by
    have hPow : Fits W (2 ^ (truncationBlocks J jStar * summaryLength jStar 2)) :=
      (hD.mono hww).of_le (prepRegionBits_le_payload n jStar)
    have hExp : truncationBlocks J jStar * summaryLength jStar 2 < W := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_right two_pos h)) hPow
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hExp.le
  have hScan : Fits W (scannedPairs J jStar) := (hscan₀.of_le (le_max_right _ _)).mono hww
  have hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J) := by
    apply (hsize₀.mono hww).of_le
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    apply Nat.mul_le_mul_left
    exact Nat.le_add_left _ _
  have hTree : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ base := by
    apply (twoPathRoot_workspace_le_stack (J := J) hJ.le).trans
    exact (Nat.le_add_right (twoPathStack H J jStar) _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hG := twoSummaryGeneratorBounds_of_workspace
    (tree := twoPathRoot H) (positions := twoPrepGeometryBase H J jStar + truncationBlocks J jStar)
    hjStar hJ.le hWidth hDegree hTree hFit hFit.le
  exact wideOnlineContributionCode_spec hjStar hJ T b q (s.preprocess db) hWidth hDegree hSummary
    hScan hCoord (hD.mono hww) hFit hFit.le (fun p => twoSummaryGeneratorSpec_of_bounds T p.1 hG)

set_option maxHeartbeats 800000 in
/-- The pair callback, including its fixed fold overhead, has a single-exponential stage bound. -/
theorem eventually_canonicalOnlineContributionTime_le {jStar : ℕ} (hjStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop, (canonicalOnlineContributionTime n jStar + 11 : ℝ) ≤
      (2 : ℝ) ^ (91 * (firstTreeStage n : ℝ) ^ 3) := by
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar] with n hJ
  let J := firstTreeStage n
  have hJ1 : 1 ≤ J := hjStar.trans hJ
  have hRank := widePairRankSteps_le_stage_pow hJ1 hJ
  have hGen := twoSummary_generator_cost_le hJ1 hJ
  let rank := widePairRankSteps J jStar
  let gen := entryGeneratorCost jStar (J - jStar)
  let summary := wideSummaryTime J jStar gen
  let finish := wideOnlineFinishSteps J jStar
  have hBound : rank + summary + finish + 64 ≤ 2 ^ (91 * J ^ 3) :=
    wideSummary_time_from_generator_bound hjStar hJ hRank hGen
  have hTime : canonicalOnlineContributionTime n jStar = rank + (summary + 9 + finish) := rfl
  have hNat : canonicalOnlineContributionTime n jStar + 11 ≤ 2 ^ (91 * J ^ 3) := by
    rw [hTime]
    exact (show rank + (summary + 9 + finish) + 11 ≤ rank + summary + finish + 64 by omega).trans hBound
  rw [show (91 : ℝ) * (firstTreeStage n : ℝ) ^ 3 = ((91 * J ^ 3 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]
  exact_mod_cast hNat

end DesignPIR.Lib.TwoServers
