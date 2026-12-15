import DesignPIR.Lib.RTreeTime.DirectFinalEntryOracle
import DesignPIR.Lib.RTreeTime.DirectFinalSummary
import DesignPIR.Lib.RTreeTime.DirectNonrootCoordinate
import DesignPIR.Lib.RTreeTime.DirectSelectorUnitEntry
import DesignPIR.Lib.RTwoTime.DirectGeneratorCompose
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-! Stage-power budgets for the direct terminal summary sweep. -/

namespace DesignPIR.Lib.RTreeTime

open Finset RTwoTime Summaries SummariesAlt TreeBuild TreeServers TwoServers
open private leaf_stage_budget_const leaf_stage_budget_of_cube leaf_stage_budget_mono
  leaf_stage_budget_polynomial leaf_entry_generator_calls_le leaf_summary_coordinate_count
  from DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-- The direct root uses the two-word generator. Descendants use the original word-sized generator. -/
def directFinalSummaryGeneratorTime (j jStar level : ℕ) : ℕ :=
  if level = 0 then directCanonicalEntryTime jStar j else entryGeneratorCost jStar (j - jStar)

/-- One direct summary coordinate completes its terminal record and evaluates the corresponding
field entry, with the appropriate root or descendant argument copy. -/
def directFinalSummaryCoordinateTime (j jStar level N genTime providerCost : ℕ) : ℕ :=
  let prepare := if level = 0 then directRootCoordinatePrepareTime jStar (j - jStar)
    else directNonrootCoordinatePrepareTime j jStar (j - jStar)
  let copyTime := if level = 0 then 5 else 4
  prepare + (copyTime + (directSelectorUnitTime j jStar genTime
    (directFinalEntryOracleTime j N providerCost) + 1)) + 4

/-- The direct summary sweep runs one coordinate loop for each terminal. -/
def directFinalSummarySweepTime (j jStar level N coords genTime providerCost : ℕ) : ℕ :=
  summaryWordsTime (truncationBlocks j jStar) coords
    (directFinalSummaryCoordinateTime j jStar level N genTime providerCost)

private theorem direct_final_summary_sweep_time_polynomial
    {j jStar level N coords genTime providerCost B : ℕ} (hj : jStar ≤ j) (hB : 1 ≤ B)
    (hN : N ≤ B) (hCoords : coords ≤ B) (hProvider : providerCost ≤ B) (hGenTime : genTime ≤ B)
    (hWidth : lagrangeWidth j ≤ B) (hCutWidth : lagrangeWidth jStar ≤ B)
    (hDegree : stageFieldDegree j ≤ B) (hBlocks : truncationBlocks j jStar ≤ B)
    (hDepth : j - jStar ≤ B) (hGen : entryGeneratorCost jStar (j - jStar) ≤ B) :
    directFinalSummarySweepTime j jStar level N coords genTime providerCost ≤ 300 * B ^ 5 := by
  have h12 : B ≤ B ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hB (by decide : 1 ≤ 2)
  have h23 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by decide : 2 ≤ 3)
  have h35 : B ^ 3 ≤ B ^ 5 := pow_le_pow_right₀ hB (by decide : 3 ≤ 5)
  let branch := j - jStar + loweringCount jStar (j - jStar)
  let calls := (2 * j) ^ (j ^ 2 / 2)
  have hRows : (branch + 1) * calls ≤ B := (leaf_entry_generator_calls_le hj).trans hGen
  have hCalls : calls ≤ B := (Nat.le_mul_of_pos_left _ (Nat.succ_pos branch)).trans hRows
  have hInstruction : entryInstructionCost j ≤ 89 * B ^ 2 := by
    unfold entryInstructionCost
    calc
      _ ≤ B * (11 * B + 14) + 64 := by gcongr
      _ = 11 * B ^ 2 + 14 * B + 64 := by ring
      _ ≤ _ := by omega
  have hPrepare : (if level = 0 then directRootCoordinatePrepareTime jStar (j - jStar)
      else directNonrootCoordinatePrepareTime j jStar (j - jStar)) ≤ 110 * B := by
    split
    · unfold directRootCoordinatePrepareTime
      omega
    · unfold directNonrootCoordinatePrepareTime directNonrootCompletionTime
      omega
  have hCopy : (if level = 0 then 5 else 4) ≤ 5 := by split <;> decide
  have hOracle : directFinalEntryOracleTime j N providerCost ≤ 47 * B := by
    unfold directFinalEntryOracleTime
    omega
  have hUnit : directSelectorUnitTime j jStar genTime (directFinalEntryOracleTime j N providerCost) ≤
      147 * B ^ 3 := by
    unfold directSelectorUnitTime
    rw [Nat.add_sub_of_le hj]
    change genTime + (2 + ((branch + 1) * calls * entryInstructionCost j +
      calls * directFinalEntryOracleTime j N providerCost + 6)) ≤ _
    calc
      _ ≤ B + (2 + (B * (89 * B ^ 2) + B * (47 * B) + 6)) := by gcongr
      _ = 89 * B ^ 3 + 47 * B ^ 2 + B + 8 := by ring
      _ ≤ _ := by omega
  have hCoordinate : directFinalSummaryCoordinateTime j jStar level N genTime providerCost + 8 ≤
      280 * B ^ 3 := by
    unfold directFinalSummaryCoordinateTime
    dsimp only
    omega
  unfold directFinalSummarySweepTime summaryWordsTime
  calc
    _ ≤ B * (B * (280 * B ^ 3) + 10) + 4 := by gcongr
    _ = 280 * B ^ 5 + 10 * B + 4 := by ring
    _ ≤ _ := by omega

/-- The concrete root and descendant generators have the same cube-exponential envelope. -/
theorem direct_final_summary_generator_time_le {J j jStar level : ℕ}
    (hStar : 1 ≤ jStar) (hj : jStar ≤ j) (hTop : j ≤ J) :
    (directFinalSummaryGeneratorTime j jStar level : ℝ) ≤
      (2 : ℝ) ^ (30 * (J : ℝ) ^ (2 * level + 3)) := by
  have hGen : directFinalSummaryGeneratorTime j jStar level ≤ 2 ^ (30 * J ^ 3) := by
    unfold directFinalSummaryGeneratorTime
    split
    · exact (directCanonicalEntryTime_le hStar hj).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTop 3)))
    · exact (twoSummary_generator_cost_le (hStar.trans hj) hj).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hTop 3)))
  exact leaf_stage_budget_of_cube (hStar.trans (hj.trans hTop)) hGen

/-- A uniform stage-power bound for the direct terminal sweep. The provider and generator
can use different stage coefficients. The fixed coordinate count is absorbed by the same
uniform coefficient used by the canonical summary preparation. -/
theorem direct_final_summary_numeric_sweep_time_le (hcounts : Statements.lem_depir_counts)
    {J jStar level j maxDepth providerCost genTime : ℕ} {Cprovider Cgen : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth)
    (hj : jStar ≤ j) (hTop : j ≤ J)
    (hProvider : (providerCost : ℝ) ≤ (2 : ℝ) ^ (Cprovider * (J : ℝ) ^ (2 * level + 3)))
    (hGenTime : (genTime : ℝ) ≤ (2 : ℝ) ^ (Cgen * (J : ℝ) ^ (2 * level + 3))) :
    (directFinalSummarySweepTime j jStar level (targetLength J jStar (level + 1))
      (Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar level)) (lagrangeQueryDictionary jStar))) genTime providerCost : ℝ) ≤
      (2 : ℝ) ^ (canonicalLeafSummaryTimeCoefficient jStar maxDepth (max Cprovider Cgen) *
        (J : ℝ) ^ (2 * level + 3)) := by
  let coords := Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar level)) (lagrangeQueryDictionary jStar))
  let coordBound := ∑ d ∈ range (maxDepth + 1),
    Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar d)) (lagrangeQueryDictionary jStar))
  let N := targetLength J jStar (level + 1)
  let S := twoSummarySlotWords J
  let A := (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)
  let C := max Cprovider Cgen
  let K := max (max C 64) (max (coordBound : ℝ) A)
  let P := (J : ℝ) ^ (2 * level + 3)
  let E := (2 : ℝ) ^ (K * P)
  let B := N + coords + providerCost + genTime + S + 1
  have hJ : 1 ≤ J := by omega
  have hCube : J ≤ J ^ 3 := Nat.le_self_pow (by decide) _
  have hPower : 2 ^ (J + 1) ≤ S := by
    unfold S twoSummarySlotWords
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hWidth (i : ℕ) (hi : i ≤ J) : lagrangeWidth i ≤ S :=
    (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hi)).trans hPower)
  have hDegree : stageFieldDegree j ≤ S := by
    have hp := Nat.mul_le_mul_left 4 (Nat.succ_le_succ hTop)
    have hJ4 : 4 * (J + 1) ≤ 2 ^ (4 * (J + 1)) := Nat.lt_two_pow_self.le
    exact hp.trans (hJ4.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hBlocks : truncationBlocks j jStar ≤ S := by
    unfold truncationBlocks
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans hPower
  have hDepth : j - jStar ≤ S := (Nat.sub_le ..).trans (hTop.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right two_pos (Nat.le_succ _)).trans hPower)))
  have hGen : entryGeneratorCost jStar (j - jStar) ≤ S :=
    (twoSummary_generator_cost_le (hStar.trans hj) hj).trans (Nat.pow_le_pow_right two_pos (by
      have hCube' := Nat.pow_le_pow_left hTop 3
      omega))
  have hSB : S ≤ B := by dsimp only [B]; omega
  have hPoly := direct_final_summary_sweep_time_polynomial (level := level) hj (B := B)
    (by dsimp only [B]; omega) (show N ≤ B by dsimp only [B]; omega)
    (show coords ≤ B by dsimp only [B]; omega) (show providerCost ≤ B by dsimp only [B]; omega)
    (show genTime ≤ B by dsimp only [B]; omega) ((hWidth j hTop).trans hSB)
    ((hWidth jStar (hj.trans hTop)).trans hSB) (hDegree.trans hSB) (hBlocks.trans hSB)
    (hDepth.trans hSB) (hGen.trans hSB)
  have h64 : (64 : ℝ) ≤ K := (le_max_right C _).trans (le_max_left ..)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 64).trans h64
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hK (by positivity))
  have hS : (S : ℝ) ≤ E := leaf_stage_budget_mono h64
    (leaf_stage_budget_of_cube (level := level) hJ (le_refl S))
  have hCoordsNat : coords ≤ coordBound := by
    change Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar level)) (lagrangeQueryDictionary jStar)) ≤ coordBound
    exact single_le_sum (f := fun d =>
      Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar d)) (lagrangeQueryDictionary jStar)))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hCoords : (coords : ℝ) ≤ E := (show (coords : ℝ) ≤ coordBound by exact_mod_cast hCoordsNat).trans
    (leaf_stage_budget_mono ((le_max_left ..).trans (le_max_right ..)) (leaf_stage_budget_const (K := coordBound) hJ))
  have hN : (N : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_right .. |>.trans (le_max_right ..))
      (canonical_leaf_target_length_stage_bound hcounts hStar hStage hLevel)
  have hC : C ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hProvider' : (providerCost : ℝ) ≤ E := leaf_stage_budget_mono ((le_max_left ..).trans hC) hProvider
  have hGenTime' : (genTime : ℝ) ≤ E := leaf_stage_budget_mono ((le_max_right ..).trans hC) hGenTime
  have hTotal : (B : ℝ) ≤ 6 * E := by
    dsimp only [B]
    push_cast
    linarith only [hN, hCoords, hProvider', hGenTime', hS, hE]
  exact leaf_stage_budget_polynomial hJ hPoly hTotal (factor := 300) (degree := 5)
    (multiplier := 6) (exponent := 40) (by decide)

/-- The task's typed coordinate enumeration has the fixed runtime cardinality. -/
theorem direct_final_summary_sweep_time_le (hcounts : Statements.lem_depir_counts)
    {n J jStar level j maxDepth providerCost genTime : ℕ} {Cprovider Cgen : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth)
    (u : TaskAt n J jStar level j) (hj : jStar ≤ j)
    (hProvider : (providerCost : ℝ) ≤ (2 : ℝ) ^ (Cprovider * (J : ℝ) ^ (2 * level + 3)))
    (hGenTime : (genTime : ℝ) ≤ (2 : ℝ) ^ (Cgen * (J : ℝ) ^ (2 * level + 3))) :
    (directFinalSummarySweepTime j jStar level (targetLength J jStar (level + 1))
      (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))) genTime providerCost : ℝ) ≤
      (2 : ℝ) ^ (canonicalLeafSummaryTimeCoefficient jStar maxDepth (max Cprovider Cgen) *
        (J : ℝ) ^ (2 * level + 3)) := by
  rw [leaf_summary_coordinate_count u]
  exact direct_final_summary_numeric_sweep_time_le hcounts hStar hStage hLevel hj
    (u.stage_eq.trans_le (Nat.sub_le ..)) hProvider hGenTime

/-- Charge the initialization and the sweep to one eventual exponent. -/
theorem direct_final_summary_time_le
    {J level initTime sweepTime : ℕ} {Cinit Csweep : ℝ} (hJ : 1 ≤ J)
    (hInit : (initTime : ℝ) ≤ (2 : ℝ) ^ (Cinit * (J : ℝ) ^ (2 * level + 3)))
    (hSweep : (sweepTime : ℝ) ≤ (2 : ℝ) ^ (Csweep * (J : ℝ) ^ (2 * level + 3))) :
    ((initTime + sweepTime : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((max Cinit Csweep + 1) * (J : ℝ) ^ (2 * level + 3)) := by
  let P := (J : ℝ) ^ (2 * level + 3)
  let C := max Cinit Csweep
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hJ)
  have hA : (initTime : ℝ) ≤ (2 : ℝ) ^ (C * P) := leaf_stage_budget_mono (le_max_left ..) hInit
  have hB : (sweepTime : ℝ) ≤ (2 : ℝ) ^ (C * P) := leaf_stage_budget_mono (le_max_right ..) hSweep
  calc
    _ ≤ (2 : ℝ) ^ (C * P) + (2 : ℝ) ^ (C * P) := by exact_mod_cast add_le_add hA hB
    _ = (2 : ℝ) ^ (1 + C * P) := by
      rw [Real.rpow_add (by positivity : 0 < (2 : ℝ)), Real.rpow_one, two_mul]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      change 1 + C * P ≤ (C + 1) * P
      rw [add_mul, one_mul]
      linarith only [hP]

/-- The mounted provider copies the retained high limb once at the root. -/
theorem direct_final_provider_copy_time_le
    {J level cost : ℕ} {C : ℝ} (hJ : 1 ≤ J) (hC : 0 ≤ C)
    (hCost : (cost : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3))) :
    ((cost + (if level = 0 then 1 else 0) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((C + 1) * (J : ℝ) ^ (2 * level + 3)) := by
  have hCopy : ((if level = 0 then 1 else 0 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (0 * (J : ℝ) ^ (2 * level + 3)) := by
    rw [zero_mul, Real.rpow_zero]
    split <;> norm_num
  simpa only [max_eq_left hC] using direct_final_summary_time_le hJ hCost hCopy

end DesignPIR.Lib.RTreeTime
