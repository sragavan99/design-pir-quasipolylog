import DesignPIR.Lib.RTreeTime.DirectLeafWeightStageInstall
import DesignPIR.Lib.RTreeTime.DirectSelectorStageTime
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-! Stage-power time bounds for the occupied leaf's direct weight sweep. -/

namespace DesignPIR.Lib.RTreeTime

open Finset TreeBuild TreeClient TreeServers

open private leaf_dimension_time_le leaf_stage_budget_mono leaf_weight_budget_mul
  from DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

set_option autoImplicit false

/-- The sum of the exact installer, provider and row-transfer charges gives a
common allowance for every depth visited by the weight sweep. -/
def directOccupiedWeightStageTime (n J jStar level : ℕ) (prepTime rowTime : ℕ → ℕ) : ℕ :=
  ∑ d ∈ range (level + 1),
    (directLeafWeightStageInstallTime J jStar d +
      (8 + (directSelectorStageTime n J jStar prepTime rowTime d + (7 * targetLength J jStar (d + 1) + 10))))

/-- The cost needed by the uniform stage budget is one of the scheduled charges. -/
theorem direct_occupied_weight_stage_time_le {n J jStar level d : ℕ} {prepTime rowTime : ℕ → ℕ}
    (hd : d ≤ level) :
    directLeafWeightStageInstallTime J jStar d +
      (8 + (directSelectorStageTime n J jStar prepTime rowTime d + (7 * targetLength J jStar (d + 1) + 10))) ≤
      directOccupiedWeightStageTime n J jStar level prepTime rowTime := by
  unfold directOccupiedWeightStageTime
  exact single_le_sum (f := fun k => directLeafWeightStageInstallTime J jStar k +
    (8 + (directSelectorStageTime n J jStar prepTime rowTime k + (7 * targetLength J jStar (k + 1) + 10))))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hd))

private noncomputable def directOccupiedWeightRowCoefficient (jStar maxDepth : ℕ) (Cprovider : ℝ) : ℝ :=
  (maxDepth * (59 * maxDepth + 94) : ℕ) + max Cprovider ((2 : ℝ) ^ ((jStar + 1) * maxDepth + 1))

set_option maxHeartbeats 600000 in
private theorem direct_occupied_weight_dispatch_time_le (hcounts : Legacy.Statements.lem_depir_counts)
    {n J jStar level maxDepth : ℕ} {prepTime rowTime : ℕ → ℕ} {Cprovider : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth)
    (hProvider : ∀ d ≤ level, (directSelectorStageTime n J jStar prepTime rowTime d : ℝ) ≤
      (2 : ℝ) ^ (Cprovider * (J : ℝ) ^ (2 * d + 3))) :
    ((3 * (level + 1) + directOccupiedWeightStageTime n J jStar level prepTime rowTime : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (directOccupiedWeightRowCoefficient jStar maxDepth Cprovider * (J : ℝ) ^ (2 * level + 3)) := by
  let N := targetLength J jStar (level + 1)
  let A := (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)
  let C := max Cprovider A
  let P := (J : ℝ) ^ (2 * level + 3)
  let E := (2 : ℝ) ^ (C * P)
  have hJ : 1 ≤ J := by omega
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hC : 0 ≤ C := (show 0 ≤ A by dsimp only [A]; positivity).trans (le_max_right ..)
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hC (by positivity))
  have hN : (N : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_right ..) (canonical_leaf_target_length_stage_bound hcounts hStar hStage hLevel)
  have hWidth : lagrangeWidth J ≤ N := target_length_mono J jStar (Nat.zero_le _)
  have hLocal (d : ℕ) (hd : d ≤ level) :
      let provider := directSelectorStageTime n J jStar prepTime rowTime d
      ((directLeafWeightStageInstallTime J jStar d +
        (8 + (provider + (7 * targetLength J jStar (d + 1) + 10))) : ℕ) : ℝ) ≤
        ((59 * maxDepth + 91 : ℕ) : ℝ) * E := by
    intro provider
    have hNd : targetLength J jStar (d + 1) ≤ N := target_length_mono J jStar (Nat.succ_le_succ hd)
    have hdStage : d * jStar < J := (Nat.mul_le_mul_right jStar (hd.trans hLevel.le)).trans_lt hStage
    have hDim : serverDimensionTime J jStar d ≤ maxDepth * (14 * N + 45) :=
      (leaf_dimension_time_le (hd.trans (Nat.le_succ _))).trans (Nat.mul_le_mul_right _ (by omega))
    have hSetup := direct_leaf_weight_stage_install_time_le hdStage
    have hProvider' : (provider : ℝ) ≤ E := by
      refine (leaf_stage_budget_mono (le_max_left Cprovider A) (hProvider d hd)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJR (by omega)) hC)
    have hCost : directLeafWeightStageInstallTime J jStar d +
        (8 + (provider + (7 * targetLength J jStar (d + 1) + 10))) ≤
        maxDepth * (14 * N + 45) + 19 * N + provider + 71 := by omega
    calc
      _ ≤ ((maxDepth * (14 * N + 45) + 19 * N + provider + 71 : ℕ) : ℝ) := by exact_mod_cast hCost
      _ ≤ (maxDepth : ℝ) * (14 * E + 45 * E) + 19 * E + E + 71 * E := by
        push_cast
        gcongr
        all_goals linarith only [hE]
      _ = _ := by push_cast; ring
  have hSum : (directOccupiedWeightStageTime n J jStar level prepTime rowTime : ℝ) ≤
      ((level + 1 : ℕ) : ℝ) * (((59 * maxDepth + 91 : ℕ) : ℝ) * E) := by
    unfold directOccupiedWeightStageTime
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ range (level + 1), ((59 * maxDepth + 91 : ℕ) : ℝ) * E := by
        exact sum_le_sum (fun d hd => hLocal d (Nat.le_of_lt_succ (mem_range.mp hd)))
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
  have hBudget : ((3 * (level + 1) + directOccupiedWeightStageTime n J jStar level prepTime rowTime : ℕ) : ℝ) ≤
      ((maxDepth * (59 * maxDepth + 94) : ℕ) : ℝ) * E := by
    calc
      _ ≤ ((level + 1 : ℕ) : ℝ) * (3 * E) +
          ((level + 1 : ℕ) : ℝ) * (((59 * maxDepth + 91 : ℕ) : ℝ) * E) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        apply add_le_add _ hSum
        rw [mul_comm 3, ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hE
      _ = ((level + 1 : ℕ) : ℝ) * ((59 * maxDepth + 94 : ℕ) : ℝ) * E := by push_cast; ring
      _ ≤ _ := by
        rw [Nat.cast_mul]
        have hCount : level + 1 ≤ maxDepth := Nat.succ_le_of_lt hLevel
        gcongr
  exact hBudget.trans (leaf_weight_budget_mul hJ)

private noncomputable def directOccupiedWeightInitCoefficient (jStar maxDepth : ℕ) : ℝ :=
  (19 + 59 * (maxDepth + 1) + 6 : ℕ) + canonicalLeafWeightBaseCoefficient jStar maxDepth

/-- A single coefficient bounds the shifted digit initializer and the direct sweep. -/
noncomputable def directOccupiedWeightTimeCoefficient (jStar maxDepth : ℕ) (Cprovider : ℝ) : ℝ :=
  max (directOccupiedWeightInitCoefficient jStar maxDepth)
    ((14 * (maxDepth + 1) + 11 : ℕ) + 1 + max (directOccupiedWeightRowCoefficient jStar maxDepth Cprovider) 0) + 1

/-- Any uniform stage-power selector estimate gives a whole occupied decoding-weight bound. -/
theorem direct_occupied_weight_time_of_selector_le (hcounts : Legacy.Statements.lem_depir_counts)
    {n J jStar level maxDepth : ℕ} {prepTime rowTime : ℕ → ℕ} {Cprovider : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth)
    (hProvider : ∀ d ≤ level, (directSelectorStageTime n J jStar prepTime rowTime d : ℝ) ≤
      (2 : ℝ) ^ (Cprovider * (J : ℝ) ^ (2 * d + 3))) :
    (directLeafWeightsTime J jStar level (directOccupiedWeightStageTime n J jStar level prepTime rowTime) : ℝ) ≤
      (2 : ℝ) ^ (directOccupiedWeightTimeCoefficient jStar maxDepth Cprovider * (J : ℝ) ^ (2 * level + 3)) := by
  let I := directOccupiedWeightInitCoefficient jStar maxDepth
  let R := directOccupiedWeightRowCoefficient jStar maxDepth Cprovider
  let S := ((14 * (maxDepth + 1) + 11 : ℕ) : ℝ) + 1 + max R 0
  let K := max I S
  let P := (J : ℝ) ^ (2 * level + 3)
  let E := (2 : ℝ) ^ (K * P)
  have hJ : 1 ≤ J := by omega
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hInit : (directLeafWeightInitTime J jStar level : ℝ) ≤ (2 : ℝ) ^ (I * P) := by
    have hShift : directLeafWeightInitTime J jStar level =
        19 + (4 + (leafWeightRadicesTime J jStar 0 (level + 1) + (8 * (level + 1) + 1))) := by
      unfold directLeafWeightInitTime canonicalLeafWeightInitTime
      omega
    rw [hShift]
    exact canonical_leaf_weight_init_time_le hcounts hStar hStage hLevel
  have hSweep := canonical_leaf_weight_sweep_time_le hJ hLevel.le
    (direct_occupied_weight_dispatch_time_le hcounts hStar hStage hLevel hProvider)
  have hInit' : (directLeafWeightInitTime J jStar level : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_left ..) hInit
  have hSweep' : (canonicalDecodingWeightPreparationCost level
      (3 * (level + 1) + directOccupiedWeightStageTime n J jStar level prepTime rowTime) : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_right ..) hSweep
  change (directLeafWeightsTime J jStar level (directOccupiedWeightStageTime n J jStar level prepTime rowTime) : ℝ) ≤
    (2 : ℝ) ^ ((K + 1) * P)
  unfold directLeafWeightsTime
  rw [Nat.cast_add]
  calc
    _ ≤ 2 * E := by linarith only [hInit', hSweep']
    _ = (2 : ℝ) ^ (1 + K * P) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hP])

end DesignPIR.Lib.RTreeTime
