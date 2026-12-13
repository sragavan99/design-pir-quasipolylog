import DesignPIR.Lib.TreeServers.CanonicalLeafCallbacks
import DesignPIR.Lib.TreeServers.SharedDescriptorNormalization
import DesignPIR.Lib.TreeServers.CanonicalDecodingWeightStages
import DesignPIR.Lib.TreeServers.CanonicalLeafWeightInit
import DesignPIR.Lib.TreeServers.LeafTerminalSummaryInit

/-! Time budgets for terminal summaries, ancestor scalars and the occupied leaf preparation. -/

namespace DesignPIR.Lib.TreeServers

open Finset Summaries SummariesAlt TreeBuild TreeClient TwoServers

set_option autoImplicit false

private theorem leaf_stage_budget_const {J level K : ℕ} (hJ : 1 ≤ J) :
    (K : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * (J : ℝ) ^ (2 * level + 3)) := by
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : (1 : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) := one_le_pow₀ hJR
  calc
    _ ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    _ = (2 : ℝ) ^ (K : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (le_mul_of_one_le_right (Nat.cast_nonneg _) hP)

private theorem leaf_stage_budget_of_cube {J level K a : ℕ} (hJ : 1 ≤ J)
    (ha : a ≤ 2 ^ (K * J ^ 3)) :
    (a : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * (J : ℝ) ^ (2 * level + 3)) := by
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : (J : ℝ) ^ 3 ≤ (J : ℝ) ^ (2 * level + 3) := pow_le_pow_right₀ hJR (by omega)
  calc
    _ ≤ ((2 ^ (K * J ^ 3) : ℕ) : ℝ) := by exact_mod_cast ha
    _ = (2 : ℝ) ^ ((K : ℝ) * (J : ℝ) ^ 3) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _))

private theorem leaf_stage_budget_mono {J level a : ℕ} {K C : ℝ} (hKC : K ≤ C)
    (ha : (a : ℝ) ≤ (2 : ℝ) ^ (K * (J : ℝ) ^ (2 * level + 3))) :
    (a : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3)) :=
  ha.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hKC (by positivity)))

private theorem leaf_stage_budget_polynomial {J level a B factor degree multiplier exponent : ℕ} {K : ℝ}
    (hJ : 1 ≤ J) (ha : a ≤ factor * B ^ degree)
    (hB : (B : ℝ) ≤ multiplier * (2 : ℝ) ^ (K * (J : ℝ) ^ (2 * level + 3)))
    (hFactor : factor * multiplier ^ degree ≤ 2 ^ exponent) :
    (a : ℝ) ≤ (2 : ℝ) ^ (((exponent : ℝ) + degree * K) * (J : ℝ) ^ (2 * level + 3)) := by
  let P := (J : ℝ) ^ (2 * level + 3)
  let E := (2 : ℝ) ^ (K * P)
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hExp : (factor : ℝ) * (multiplier : ℝ) ^ degree ≤ (2 : ℝ) ^ (exponent * P) := by
    calc
      _ ≤ ((2 ^ exponent : ℕ) : ℝ) := by exact_mod_cast hFactor
      _ = (2 : ℝ) ^ (exponent : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hP)
  have hEPow : E ^ degree = (2 : ℝ) ^ ((degree : ℝ) * (K * P)) := by
    dsimp only [E]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (K * P)]
  calc
    _ ≤ (factor : ℝ) * (B : ℝ) ^ degree := by exact_mod_cast ha
    _ ≤ (factor : ℝ) * ((multiplier : ℝ) * E) ^ degree := by gcongr
    _ = ((factor : ℝ) * (multiplier : ℝ) ^ degree) * E ^ degree := by rw [mul_pow, mul_assoc]
    _ ≤ (2 : ℝ) ^ (exponent * P) * E ^ degree := mul_le_mul_of_nonneg_right hExp (by positivity)
    _ = _ := by rw [hEPow, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]; congr 1; ring

private theorem leaf_entry_generator_calls_le {j jStar : ℕ} (hj : jStar ≤ j) :
    ((j - jStar) + loweringCount jStar (j - jStar) + 1) * (2 * j) ^ (j ^ 2 / 2) ≤
      entryGeneratorCost jStar (j - jStar) := by
  let b := (j - jStar) + loweringCount jStar (j - jStar)
  let c := (2 * j) ^ (j ^ 2 / 2)
  unfold entryGeneratorCost
  rw [Nat.add_sub_of_le hj]
  change (b + 1) * c ≤ entryLevelsCost jStar (j - jStar) +
    (3 * b + 1) * c * (8 * (j + 1) + 80 + 2) + 30
  have h₁ : (b + 1) * c ≤ (3 * b + 1) * c := Nat.mul_le_mul_right _ (by omega)
  have h₂ : (3 * b + 1) * c ≤ (3 * b + 1) * c * (8 * (j + 1) + 80 + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The argument setup, stack initialization and packed summary sweep on one occupied leaf. -/
def canonicalLeafSummaryTime (j jStar queryWidth coordinates providerCost : ℕ) : ℕ :=
  let prepare := finalTerminalCoordinatePrepareTime j jStar (j - jStar)
  let evaluate := finalTerminalPackedEvaluateTime j jStar queryWidth (10 + providerCost)
  14 + (leafTerminalSummaryLocalTime j jStar + 40) +
    summaryWordsTime (truncationBlocks j jStar) coordinates (prepare + evaluate + 4)

private theorem canonical_leaf_summary_time_polynomial
    {j jStar N coords providerCost B : ℕ} (hj : jStar ≤ j) (hB : 1 ≤ B)
    (hN : N ≤ B) (hCoords : coords ≤ B) (hProvider : providerCost ≤ B)
    (hWidth : lagrangeWidth j ≤ B) (hCutWidth : lagrangeWidth jStar ≤ B)
    (hDegree : stageFieldDegree j ≤ B) (hBlocks : truncationBlocks j jStar ≤ B)
    (hDepth : j - jStar ≤ B) (hStack : canonicalSelectorStackWords jStar (j - jStar) ≤ B)
    (hGen : entryGeneratorCost jStar (j - jStar) ≤ B) :
    canonicalLeafSummaryTime j jStar N coords providerCost ≤ 600 * B ^ 5 := by
  have h12 : B ≤ B ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hB (by decide : 1 ≤ 2)
  have h23 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by decide : 2 ≤ 3)
  have h35 : B ^ 3 ≤ B ^ 5 := pow_le_pow_right₀ hB (by decide : 3 ≤ 5)
  let b := j - jStar + loweringCount jStar (j - jStar)
  let c := (2 * j) ^ (j ^ 2 / 2)
  have hRows : (b + 1) * c ≤ B := (leaf_entry_generator_calls_le hj).trans hGen
  have hCalls : c ≤ B := (Nat.le_mul_of_pos_left _ (Nat.succ_pos b)).trans hRows
  have hInstr : entryInstructionCost j ≤ 89 * B ^ 2 := by
    unfold entryInstructionCost
    calc
      _ ≤ B * (11 * B + 14) + 64 := by gcongr
      _ = 11 * B ^ 2 + 14 * B + 64 := by ring
      _ ≤ _ := by omega
  have hCompletion : verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) ≤ 131 * B := by
    unfold verifiedTerminalCompletionTime regionAssignmentsTime
    omega
  have hPrepare : finalTerminalCoordinatePrepareTime j jStar (j - jStar) ≤ 187 * B := by
    unfold finalTerminalCoordinatePrepareTime
    omega
  have hOracle : finalPackedEntryOracleTime j N (10 + providerCost) ≤ 51 * B := by
    unfold finalPackedEntryOracleTime
    omega
  have hEval : finalTerminalPackedEvaluateTime j jStar N (10 + providerCost) ≤ 152 * B ^ 3 := by
    unfold finalTerminalPackedEvaluateTime summaryUnitPathTime
    rw [Nat.add_sub_of_le hj]
    change 3 + (entryGeneratorCost jStar (j - jStar) +
      ((b + 1) * c * entryInstructionCost j + c * finalPackedEntryOracleTime j N (10 + providerCost) + 7) + 1) ≤ _
    calc
      _ ≤ 3 + (B + (B * (89 * B ^ 2) + B * (51 * B) + 7) + 1) := by gcongr
      _ = 89 * B ^ 3 + 51 * B ^ 2 + B + 11 := by ring
      _ ≤ _ := by omega
  have hArray : summaryWordsTime (truncationBlocks j jStar) coords
      (finalTerminalCoordinatePrepareTime j jStar (j - jStar) +
        finalTerminalPackedEvaluateTime j jStar N (10 + providerCost) + 4) ≤ 370 * B ^ 5 := by
    have hEntry : finalTerminalCoordinatePrepareTime j jStar (j - jStar) +
        finalTerminalPackedEvaluateTime j jStar N (10 + providerCost) + 4 + 8 ≤ 351 * B ^ 3 := by omega
    unfold summaryWordsTime
    calc
      _ ≤ B * (B * (351 * B ^ 3) + 10) + 4 := by gcongr
      _ = 351 * B ^ 5 + 10 * B + 4 := by ring
      _ ≤ _ := by omega
  unfold canonicalLeafSummaryTime leafTerminalSummaryLocalTime regionAssignmentsTime
  dsimp only
  omega

private theorem leaf_summary_coordinate_count {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) :
    Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)) =
    Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar level)) (lagrangeQueryDictionary jStar)) := by
  unfold lagrangeQueryDictionary
  rw [TwoBuild.card_tableCoord_cappedDictionary, TwoBuild.card_tableCoord_cappedDictionary,
    u.alphabet_card, Fintype.card_fin, alphabet_bits_eq]

/-- The leaf query width has the exponent needed by the callback's time and
scratch bounds. -/
theorem canonical_leaf_target_length_stage_bound (hcounts : Statements.lem_depir_counts)
    {J jStar level maxDepth : ℕ} (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth) :
    (targetLength J jStar (level + 1) : ℝ) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ ((jStar + 1) * maxDepth + 1) * (J : ℝ) ^ (2 * level + 3)) := by
  have hCount := ((hcounts J jStar maxDepth hStar hStage).1 (level + 1) (Nat.succ_le_of_lt hLevel)).1
  have hLen : (targetLength J jStar (level + 1) : ℝ) ≤ (depirLevelBounds J jStar (level + 1)).targetLength := by
    exact_mod_cast (TreeBuild.level_lengths_le J jStar (level + 1)).1
  refine hLen.trans ((le_add_of_nonneg_left zero_le_one).trans ?_)
  apply (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).1
  apply hCount.trans
  rw [show 2 * (level + 1) + 1 = 2 * level + 3 by omega]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hLevel)) _)) (by positivity)

/-- A single coefficient bounds summary preparation at every leaf of the fixed tree. -/
noncomputable def canonicalLeafSummaryTimeCoefficient (jStar maxDepth : ℕ) (C : ℝ) : ℝ :=
  let coordinateBound := ∑ d ∈ range (maxDepth + 1),
    Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar d)) (lagrangeQueryDictionary jStar))
  40 + 5 * max (max C 64) (max (coordinateBound : ℝ) ((2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)))

theorem canonical_leaf_summary_time_le (hcounts : Statements.lem_depir_counts)
    {n J jStar level j maxDepth providerCost : ℕ} {C : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth)
    (u : TaskAt n J jStar level j) (hj : jStar ≤ j)
    (hProvider : (providerCost : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3))) :
    (canonicalLeafSummaryTime j jStar (targetLength J jStar (level + 1))
      (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))) providerCost : ℝ) ≤
      (2 : ℝ) ^ (canonicalLeafSummaryTimeCoefficient jStar maxDepth C * (J : ℝ) ^ (2 * level + 3)) := by
  let coords := Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))
  let coordBound := ∑ d ∈ range (maxDepth + 1),
    Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar d)) (lagrangeQueryDictionary jStar))
  let N := targetLength J jStar (level + 1)
  let S := twoSummarySlotWords J
  let A := (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)
  let K := max (max C 64) (max (coordBound : ℝ) A)
  let P := (J : ℝ) ^ (2 * level + 3)
  let E := (2 : ℝ) ^ (K * P)
  let B := N + coords + providerCost + S + 1
  have hJ : 1 ≤ J := by omega
  have hjJ : j ≤ J := u.stage_eq.trans_le (Nat.sub_le ..)
  have hJcube : J ≤ J ^ 3 := Nat.le_self_pow (by decide) _
  have hTop : 2 ^ (J + 1) ≤ S := by
    unfold S twoSummarySlotWords
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hWidth (i : ℕ) (hi : i ≤ J) : lagrangeWidth i ≤ S :=
    (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hi)).trans hTop)
  have hDegree : stageFieldDegree j ≤ S := by
    have hp := Nat.mul_le_mul_left 4 (Nat.succ_le_succ hjJ)
    have hJ4 : 4 * (J + 1) ≤ 2 ^ (4 * (J + 1)) := Nat.lt_two_pow_self.le
    exact hp.trans (hJ4.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hBlocks : truncationBlocks j jStar ≤ S := by
    unfold truncationBlocks
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans hTop
  have hDepth : j - jStar ≤ S := (Nat.sub_le ..).trans (hjJ.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right two_pos (Nat.le_succ _)).trans hTop)))
  have hStack : canonicalSelectorStackWords jStar (j - jStar) ≤ S := by
    rw [canonical_selector_stack_words_eq]
    exact (twoSummary_stack_le_slot (hStar.trans hj) hj).trans (canonical_selector_summary_slot_le hjJ)
  have hGen : entryGeneratorCost jStar (j - jStar) ≤ S :=
    (twoSummary_generator_cost_le (hStar.trans hj) hj).trans (Nat.pow_le_pow_right two_pos (by
      have hCube := Nat.pow_le_pow_left hjJ 3
      omega))
  have hSB : S ≤ B := by dsimp only [B]; omega
  have hPoly := canonical_leaf_summary_time_polynomial hj (B := B) (by dsimp only [B]; omega)
    (show N ≤ B by dsimp only [B]; omega) (show coords ≤ B by dsimp only [B]; omega)
    (show providerCost ≤ B by dsimp only [B]; omega) ((hWidth j hjJ).trans hSB)
    ((hWidth jStar (hj.trans hjJ)).trans hSB) (hDegree.trans hSB) (hBlocks.trans hSB)
    (hDepth.trans hSB) (hStack.trans hSB) (hGen.trans hSB)
  have h64 : (64 : ℝ) ≤ K := (le_max_right C _).trans (le_max_left ..)
  have hK₀ : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 64).trans h64
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hK₀ (by positivity))
  have hS : (S : ℝ) ≤ E := leaf_stage_budget_mono h64
    (leaf_stage_budget_of_cube (level := level) hJ (le_refl S))
  have hCoordsNat : coords ≤ coordBound := by
    change Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)) ≤ coordBound
    rw [leaf_summary_coordinate_count u]
    exact single_le_sum (f := fun d =>
      Fintype.card (TableCoordinate (Fin (2 ^ alphabetBits jStar d)) (lagrangeQueryDictionary jStar)))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hCoords : (coords : ℝ) ≤ E := (show (coords : ℝ) ≤ coordBound by exact_mod_cast hCoordsNat).trans
    (leaf_stage_budget_mono ((le_max_left ..).trans (le_max_right ..)) (leaf_stage_budget_const (K := coordBound) hJ))
  have hN : (N : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_right .. |>.trans (le_max_right ..))
      (canonical_leaf_target_length_stage_bound hcounts hStar hStage hLevel)
  have hCost : (providerCost : ℝ) ≤ E :=
    leaf_stage_budget_mono ((le_max_left ..).trans (le_max_left ..)) hProvider
  have hTotal : (B : ℝ) ≤ 5 * E := by
    dsimp only [B]
    push_cast
    linarith only [hN, hCoords, hCost, hS, hE]
  exact leaf_stage_budget_polynomial hJ hPoly hTotal (factor := 600) (degree := 5)
    (multiplier := 5) (exponent := 40) (by decide)

/-- This coefficient is uniform in the number of active earlier ancestors. -/
def canonicalLeafScalarTimeCoefficient (jStar maxDepth : ℕ) : ℕ :=
  45 * (maxDepth + 1) + 6 + maxDepth * (51 + 12019 * (2 ^ jStar) ^ 8) + 64

theorem canonical_leaf_normalize_scalar_time_le {J jStar level maxDepth : ℕ}
    (hJ : 1 ≤ J) (hLevel : level ≤ maxDepth) :
    ((sharedDescriptorNormalizeTime (level + 1) + (1 + level * canonicalAncestorScalarStageTime J jStar) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((canonicalLeafScalarTimeCoefficient jStar maxDepth : ℝ) * (J : ℝ) ^ (2 * level + 3)) := by
  let S := twoSummarySlotWords J
  let A := 12019 * (2 ^ jStar) ^ 8
  let K := 45 * (maxDepth + 1) + 6 + maxDepth * (51 + A)
  have hS : 1 ≤ S := Nat.one_le_two_pow
  have hPower : (2 ^ J : ℕ) ^ 8 ≤ S := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right two_pos
    have hCube : J ≤ J ^ 3 := Nat.le_self_pow (by decide) _
    change J * 8 ≤ 64 * J ^ 3
    omega
  have hScalar : canonicalAncestorScalarStageTime J jStar ≤ (51 + A) * S := by
    calc
      _ ≤ 51 * S + A * S := Nat.add_le_add
        (by simpa only [mul_one] using Nat.mul_le_mul_left 51 hS) (Nat.mul_le_mul_left A hPower)
      _ = _ := by ring
  have hNat : sharedDescriptorNormalizeTime (level + 1) + (1 + level * canonicalAncestorScalarStageTime J jStar)
      ≤ K * S := by
    have hNorm : sharedDescriptorNormalizeTime (level + 1) + 1 ≤ 45 * (maxDepth + 1) + 6 := by
      unfold sharedDescriptorNormalizeTime normalizeComponentPathsTime
      omega
    calc
      _ ≤ (sharedDescriptorNormalizeTime (level + 1) + 1) + maxDepth * ((51 + A) * S) := by
        rw [← Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul hLevel hScalar) _
      _ ≤ (45 * (maxDepth + 1) + 6) * S + maxDepth * ((51 + A) * S) := Nat.add_le_add_right
        (hNorm.trans (Nat.le_mul_of_pos_right _ (by omega))) _
      _ = _ := by dsimp only [K]; ring
  have hReal : (S : ℝ) ≤ 1 * (2 : ℝ) ^ ((64 : ℝ) * (J : ℝ) ^ (2 * level + 3)) := by
    rw [one_mul]
    exact leaf_stage_budget_of_cube hJ (le_refl S)
  have h := leaf_stage_budget_polynomial hJ (by simpa only [pow_one] using hNat)
    hReal (factor := K) (multiplier := 1) (degree := 1) (exponent := K) (by simp [Nat.lt_two_pow_self.le])
  simpa only [canonicalLeafScalarTimeCoefficient, K, A, Nat.cast_add, Nat.cast_one, one_mul, Nat.cast_ofNat] using h

/-- Combine the fixed normalization and scalar bound with certified terminal
summary and decoding-weight bounds. -/
theorem canonical_leaf_occupied_time_le {J jStar level maxDepth summary weight : ℕ} {Csummary Cweight : ℝ}
    (hJ : 1 ≤ J) (hLevel : level ≤ maxDepth)
    (hSummary : (summary : ℝ) ≤ (2 : ℝ) ^ (Csummary * (J : ℝ) ^ (2 * level + 3)))
    (hWeight : (weight : ℝ) ≤ (2 : ℝ) ^ (Cweight * (J : ℝ) ^ (2 * level + 3))) :
    let C := max (canonicalLeafScalarTimeCoefficient jStar maxDepth : ℝ) (max Csummary Cweight)
    ((sharedDescriptorNormalizeTime (level + 1) +
      ((1 + level * canonicalAncestorScalarStageTime J jStar) + (summary + weight)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((C + 3) * (J : ℝ) ^ (2 * level + 3)) := by
  intro C
  have hScalar := leaf_stage_budget_mono (C := C) (le_max_left _ _)
    (canonical_leaf_normalize_scalar_time_le (jStar := jStar) hJ hLevel)
  have hSummary' := leaf_stage_budget_mono (C := C) ((le_max_left _ _).trans (le_max_right _ _)) hSummary
  have hWeight' := leaf_stage_budget_mono (C := C) ((le_max_right _ _).trans (le_max_right _ _)) hWeight
  have hC : 0 ≤ C := (Nat.cast_nonneg _).trans (le_max_left _ _)
  have h := canonical_leaf_preparation_time_le hJ hC hScalar hSummary' hWeight'
  rw [← Nat.add_assoc]
  exact (Nat.cast_le.mpr (Nat.le_add_right ..)).trans h

/-- A fixed stage count multiplies the stage allowance by a fixed coefficient. -/
theorem canonical_leaf_weight_sweep_time_le {J level maxDepth rowCost : ℕ} {C : ℝ}
    (hJ : 1 ≤ J) (hLevel : level ≤ maxDepth)
    (hRow : (rowCost : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3))) :
    (canonicalDecodingWeightPreparationCost level rowCost : ℝ) ≤
      (2 : ℝ) ^ (((14 * (maxDepth + 1) + 11 : ℕ) + 1 + max C 0) * (J : ℝ) ^ (2 * level + 3)) := by
  let K := 14 * (maxDepth + 1) + 11
  let E := (2 : ℝ) ^ (max C 0 * (J : ℝ) ^ (2 * level + 3))
  let B := rowCost + 1
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg (le_max_right ..) (by positivity))
  have hT : (rowCost : ℝ) ≤ E := leaf_stage_budget_mono (le_max_left ..) hRow
  have hB : (B : ℝ) ≤ 2 * E := by dsimp only [B]; push_cast; linarith only [hT, hE]
  have hNum : canonicalDecodingWeightPreparationCost level rowCost ≤ K * B := by
    unfold canonicalDecodingWeightPreparationCost terminalQueryRowsCost
    calc
      _ ≤ 5 + (maxDepth + 1) * (rowCost + 7) + (7 * (maxDepth + 1) + 6) := by
        rw [mul_one]
        gcongr
      _ ≤ _ := by dsimp only [K, B]; nlinarith only [Nat.zero_le (maxDepth * rowCost)]
  have hh : K * 2 ^ 1 ≤ 2 ^ (K + 1) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h := leaf_stage_budget_polynomial hJ (by simpa only [pow_one] using hNum) hB
    (factor := K) (degree := 1) (multiplier := 2) (exponent := K + 1) hh
  simpa only [K, Nat.cast_add, Nat.cast_one, one_mul] using h

private theorem leaf_dimension_time_le {J jStar stage last : ℕ} (hStage : stage ≤ last) :
    serverDimensionTime J jStar stage ≤ (stage + 1) * (14 * targetLength J jStar last + 45) := by
  let N := targetLength J jStar last
  have hStep (k : ℕ) (hk : k ≤ last) : lengthStepTime J jStar k ≤ 14 * N + 45 := by
    have hLen := target_length_mono J jStar hk
    have h₁ := (min_le_left (targetLength J jStar k) (queryCap J jStar k)).trans hLen
    have h₂ := (min_le_left (targetLength J jStar k) (answerCap J jStar k)).trans hLen
    unfold lengthStepTime
    omega
  induction stage with
  | zero => simpa only [serverDimensionTime, zero_add, one_mul] using hStep 0 hStage
  | succ k ih =>
    rw [serverDimensionTime, Nat.add_mul (k + 1) 1, one_mul]
    exact Nat.add_le_add (ih ((Nat.le_succ k).trans hStage)) (hStep (k + 1) hStage)

private theorem leaf_weight_radices_time_le {J jStar first count last : ℕ} (hCount : first + count ≤ last + 1) :
    leafWeightRadicesTime J jStar first count ≤
      1 + count * (14 * targetLength J jStar last + 37) := by
  let N := targetLength J jStar last
  induction count generalizing first with
  | zero => simp [leafWeightRadicesTime]
  | succ count ih =>
    have hStep : messageDimensionsTime J jStar first + 5 ≤ 14 * N + 37 := by
      have hLen := target_length_mono J jStar (show first ≤ last by omega)
      have h₁ := (min_le_left (targetLength J jStar first) (queryCap J jStar first)).trans hLen
      have h₂ := (min_le_left (targetLength J jStar first) (answerCap J jStar first)).trans hLen
      unfold messageDimensionsTime
      omega
    have hRest := ih (first := first + 1) (by omega)
    rw [leafWeightRadicesTime, Nat.add_mul count 1, one_mul]
    omega

/-- One fixed allowance for the selected stage's copies, setup, exact provider
and row transfer at every ancestor of the leaf. -/
noncomputable def canonicalLeafWeightRowTime (n jStar level : ℕ) : ℕ :=
  let J := firstTreeStage n
  ∑ i ∈ range (level + 1),
    (decodingWeightStageSetupTime J jStar i (lagrangeWidth (J - i * jStar)) +
      (8 + (canonicalSelectorProviderTime n jStar i + (7 * targetLength J jStar (i + 1) + 10))))

theorem decoding_weight_stage_time_le_leaf {n jStar level i : ℕ} (hi : i ≤ level) :
    let J := firstTreeStage n
    decodingWeightStageSetupTime J jStar i (lagrangeWidth (J - i * jStar)) +
      (8 + (canonicalSelectorProviderTime n jStar i + (7 * targetLength J jStar (i + 1) + 10))) ≤
      canonicalLeafWeightRowTime n jStar level := by
  intro J
  unfold canonicalLeafWeightRowTime
  exact single_le_sum (f := fun k => decodingWeightStageSetupTime J jStar k (lagrangeWidth (J - k * jStar)) +
    (8 + (canonicalSelectorProviderTime n jStar k + (7 * targetLength J jStar (k + 1) + 10))))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem leaf_weight_budget_mul {J level K : ℕ} {C : ℝ} (hJ : 1 ≤ J) :
    (K : ℝ) * (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3)) ≤
      (2 : ℝ) ^ (((K : ℝ) + C) * (J : ℝ) ^ (2 * level + 3)) := by
  rw [add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (leaf_stage_budget_const hJ) (by positivity)

noncomputable def canonicalLeafWeightBaseCoefficient (jStar maxDepth : ℕ) : ℝ :=
  max (canonicalSelectorTimeCoefficient jStar maxDepth) ((2 : ℝ) ^ ((jStar + 1) * maxDepth + 1))

noncomputable def canonicalLeafWeightRowCoefficient (jStar maxDepth : ℕ) : ℝ :=
  ((maxDepth + 1) * (59 * (maxDepth + 1) + 113) : ℕ) + canonicalLeafWeightBaseCoefficient jStar maxDepth

theorem canonical_leaf_weight_dispatch_time_le (hcounts : Statements.lem_depir_counts)
    {n jStar level maxDepth : ℕ} (hStar : 1 ≤ jStar)
    (hStage : maxDepth * jStar < firstTreeStage n) (hLevel : level < maxDepth) :
    ((3 * (level + 1) + canonicalLeafWeightRowTime n jStar level : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (canonicalLeafWeightRowCoefficient jStar maxDepth *
        (firstTreeStage n : ℝ) ^ (2 * level + 3)) := by
  let J := firstTreeStage n
  let N := targetLength J jStar (level + 1)
  let C := canonicalLeafWeightBaseCoefficient jStar maxDepth
  let P := (J : ℝ) ^ (2 * level + 3)
  let E := (2 : ℝ) ^ (C * P)
  have hJ : 1 ≤ J := by omega
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hC : 0 ≤ C := (by positivity : 0 ≤ (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)).trans (le_max_right ..)
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hC (by positivity))
  have hN : (N : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_right ..) (canonical_leaf_target_length_stage_bound hcounts hStar hStage hLevel)
  have hLocal (i : ℕ) (hi : i ≤ level) :
      let provider := canonicalSelectorProviderTime n jStar i
      let width := lagrangeWidth (J - i * jStar)
      ((decodingWeightStageSetupTime J jStar i width + (8 + (provider + (7 * targetLength J jStar (i + 1) + 10))) : ℕ) : ℝ) ≤
        ((59 * (maxDepth + 1) + 110 : ℕ) : ℝ) * E := by
    intro provider width
    have hN' : targetLength J jStar (i + 1) ≤ N := target_length_mono J jStar (Nat.succ_le_succ hi)
    have hWidth : width ≤ N := by
      refine (show width ≤ lagrangeWidth J from ?_).trans (target_length_mono J jStar (Nat.zero_le _))
      unfold width lagrangeWidth
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (Nat.sub_le ..))) _
    have hStage' : i * jStar < J := (Nat.mul_le_mul_right _ (hi.trans hLevel.le)).trans_lt hStage
    have hDim := (canonical_row_dimensions_time_le hStage').trans
      (leaf_dimension_time_le (jStar := jStar) (hi.trans (Nat.le_succ _)))
    have hCount : i + 1 ≤ maxDepth + 1 := Nat.succ_le_succ (hi.trans hLevel.le)
    have hD : canonicalRowDimensionsTime J jStar i ≤ (maxDepth + 1) * (14 * N + 45) :=
      hDim.trans (Nat.mul_le_mul_right _ hCount)
    have hProvider := canonical_selector_provider_time_le hcounts hStar (Nat.zero_lt_of_lt hLevel) hStage i
      (hi.trans_lt hLevel)
    have hExp : (J : ℝ) ^ (2 * i + 3) ≤ P := pow_le_pow_right₀ hJR (by omega)
    have hProvider' : (provider : ℝ) ≤ E := hProvider.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      ((mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans (mul_le_mul_of_nonneg_left hExp hC)))
    have hCost :
        decodingWeightStageSetupTime J jStar i width +
          (8 + (provider + (7 * targetLength J jStar (i + 1) + 10))) ≤
          (maxDepth + 1) * (14 * N + 45) + 35 * N + provider + 70 := by
      unfold decodingWeightStageSetupTime regionAssignmentsTime
      omega
    calc
      _ ≤ (((maxDepth + 1) * (14 * N + 45) + 35 * N + provider + 70 : ℕ) : ℝ) := by exact_mod_cast hCost
      _ ≤ ((maxDepth + 1 : ℕ) : ℝ) * (14 * E + 45 * E) + 35 * E + E + 70 * E := by
        push_cast
        gcongr
        all_goals linarith only [hE]
      _ ≤ _ := by
        push_cast
        have hE₀ : 0 ≤ E := zero_le_one.trans hE
        nlinarith only [hE₀]
  have hSum : (canonicalLeafWeightRowTime n jStar level : ℝ) ≤
      ((level + 1 : ℕ) : ℝ) * ((59 * (maxDepth + 1) + 110 : ℕ) : ℝ) * E := by
    unfold canonicalLeafWeightRowTime
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ range (level + 1), ((59 * (maxDepth + 1) + 110 : ℕ) : ℝ) * E := by
        apply sum_le_sum
        intro i hi
        exact hLocal i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, mul_assoc]
  have hNat : ((3 * (level + 1) + canonicalLeafWeightRowTime n jStar level : ℕ) : ℝ) ≤
      (((maxDepth + 1) * (59 * (maxDepth + 1) + 113) : ℕ) : ℝ) * E := by
    calc
      _ ≤ ((level + 1 : ℕ) : ℝ) * (3 * E) +
          ((level + 1 : ℕ) : ℝ) * ((59 * (maxDepth + 1) + 110 : ℕ) : ℝ) * E := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        apply add_le_add _ hSum
        rw [mul_comm 3, ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hE
      _ = ((level + 1 : ℕ) : ℝ) * ((59 * (maxDepth + 1) + 113 : ℕ) : ℝ) * E := by push_cast; ring
      _ ≤ _ := by
        rw [Nat.cast_mul]
        gcongr
  exact hNat.trans (leaf_weight_budget_mul hJ)

/-- The fixed copies for digit initialization and the radix sweep share the
same exponent as the decoding-weight stage sweep. -/
theorem canonical_leaf_weight_init_time_le (hcounts : Statements.lem_depir_counts)
    {J jStar level maxDepth extra : ℕ} (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth) :
    ((extra + (4 + (leafWeightRadicesTime J jStar 0 (level + 1) + (8 * (level + 1) + 1))) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((extra + 59 * (maxDepth + 1) + 6 : ℕ) + canonicalLeafWeightBaseCoefficient jStar maxDepth) *
        (J : ℝ) ^ (2 * level + 3)) := by
  let N := targetLength J jStar (level + 1)
  let C := canonicalLeafWeightBaseCoefficient jStar maxDepth
  let E := (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3))
  have hJ : 1 ≤ J := by omega
  have hC : 0 ≤ C := (by positivity : 0 ≤ (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)).trans (le_max_right ..)
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hC (by positivity))
  have hN : (N : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_right ..) (canonical_leaf_target_length_stage_bound hcounts hStar hStage hLevel)
  have hRad := leaf_weight_radices_time_le (J := J) (jStar := jStar) (first := 0) (count := level + 1)
    (last := level + 1) (by omega)
  have hCount : level + 1 ≤ maxDepth + 1 := Nat.succ_le_succ hLevel.le
  have hStep := Nat.mul_le_mul_right (14 * N + 37) hCount
  have hNum : extra + (4 + (leafWeightRadicesTime J jStar 0 (level + 1) + (8 * (level + 1) + 1))) ≤
      extra + (maxDepth + 1) * (14 * N + 45) + 6 := by
    change leafWeightRadicesTime J jStar 0 (level + 1) ≤ 1 + (level + 1) * (14 * N + 37) at hRad
    rw [show (maxDepth + 1) * (14 * N + 45) =
      (maxDepth + 1) * (14 * N + 37) + 8 * (maxDepth + 1) by ring]
    omega
  calc
    _ ≤ ((extra + (maxDepth + 1) * (14 * N + 45) + 6 : ℕ) : ℝ) := by exact_mod_cast hNum
    _ ≤ (extra : ℝ) * E + ((maxDepth + 1 : ℕ) : ℝ) * (14 * E + 45 * E) + 6 * E := by
      push_cast
      gcongr
      · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hE
      all_goals linarith only [hE]
    _ = (((extra + 59 * (maxDepth + 1) + 6 : ℕ)) : ℝ) * E := by push_cast; ring
    _ ≤ _ := leaf_weight_budget_mul hJ

/-- A single coefficient for the common digit initialization and weight sweep. -/
noncomputable def canonicalLeafWeightTimeCoefficient (jStar maxDepth : ℕ) : ℝ :=
  max ((16 + 59 * (maxDepth + 1) + 6 : ℕ) + canonicalLeafWeightBaseCoefficient jStar maxDepth)
    ((14 * (maxDepth + 1) + 11 : ℕ) + 1 + max (canonicalLeafWeightRowCoefficient jStar maxDepth) 0) + 3

set_option maxHeartbeats 650000 in
theorem canonical_leaf_weight_time_le (hcounts : Statements.lem_depir_counts)
    {n jStar level maxDepth : ℕ} (hStar : 1 ≤ jStar)
    (hStage : maxDepth * jStar < firstTreeStage n) (hLevel : level < maxDepth) :
    ((canonicalLeafWeightInitTime (firstTreeStage n) jStar level +
      canonicalDecodingWeightPreparationCost level (3 * (level + 1) + canonicalLeafWeightRowTime n jStar level) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (canonicalLeafWeightTimeCoefficient jStar maxDepth *
        (firstTreeStage n : ℝ) ^ (2 * level + 3)) := by
  let J := firstTreeStage n
  let I := (16 + 59 * (maxDepth + 1) + 6 : ℕ) + canonicalLeafWeightBaseCoefficient jStar maxDepth
  let S := (14 * (maxDepth + 1) + 11 : ℕ) + 1 + max (canonicalLeafWeightRowCoefficient jStar maxDepth) 0
  let K := max I S
  have hJ : 1 ≤ J := by omega
  have hInit : (canonicalLeafWeightInitTime J jStar level : ℝ) ≤
      (2 : ℝ) ^ (I * (J : ℝ) ^ (2 * level + 3)) := by
    simpa only [canonicalLeafWeightInitTime, ← Nat.add_assoc, show 16 + 4 = 20 from rfl] using
      canonical_leaf_weight_init_time_le hcounts (extra := 16) hStar hStage hLevel
  have hSweep := canonical_leaf_weight_sweep_time_le (level := level) hJ hLevel.le
    (canonical_leaf_weight_dispatch_time_le hcounts hStar hStage hLevel)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hK : 0 ≤ K := hS.trans (le_max_right ..)
  have h := canonical_leaf_preparation_time_le hJ hK
    (leaf_stage_budget_mono (le_max_left ..) hInit)
    (leaf_stage_budget_mono (le_max_right ..) hSweep) (probe := 0)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (K * (J : ℝ) ^ (2 * level + 3)))
  change _ ≤ (2 : ℝ) ^ ((K + 3) * (J : ℝ) ^ (2 * level + 3))
  have h' : ((canonicalLeafWeightInitTime J jStar level +
      canonicalDecodingWeightPreparationCost level (3 * (level + 1) + canonicalLeafWeightRowTime n jStar level) + 3 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((K + 3) * (J : ℝ) ^ (2 * level + 3)) := by
    simpa only [add_zero] using h
  exact (Nat.cast_le.mpr (Nat.le_add_right ..)).trans h'

end DesignPIR.Lib.TreeServers
