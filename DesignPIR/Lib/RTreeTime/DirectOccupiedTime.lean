import DesignPIR.Lib.RTreeTime.DirectTerminalRows
import DesignPIR.Lib.RTreeTime.DirectRecordInstall
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-! Time for the occupied direct leaf schedule, including the final scanner setup. -/

namespace DesignPIR.Lib.RTreeTime

open TreeServers
open private leaf_stage_budget_const leaf_stage_budget_mono
  from DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-- Combine the multiplier, summary, decoding-weight, descriptor, and scanner setup costs. -/
theorem direct_occupied_schedule_time_le {J jStar level Tsummary Tweight : ℕ} {Csummary Cweight : ℝ}
    (hJ : 1 ≤ J) (hStar : 1 ≤ jStar) (hStage : (level + 1) * jStar ≤ J)
    (hSummary : (Tsummary : ℝ) ≤ (2 : ℝ) ^ (Csummary * (J : ℝ) ^ (2 * level + 3)))
    (hWeight : (Tweight : ℝ) ≤ (2 : ℝ) ^ (Cweight * (J : ℝ) ^ (2 * level + 3))) :
    ((directTerminalRowsTime (J - level * jStar) jStar +
      (Tsummary + (Tweight + (3 + directRecordDescriptorTableTime J (level + 1) + 11))) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((max (max Csummary Cweight) 32 + 3) * (J : ℝ) ^ (2 * level + 3)) := by
  let P := (J : ℝ) ^ (2 * level + 3)
  let K := max (max Csummary Cweight) 32
  let E := (2 : ℝ) ^ (K * P)
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hJ)
  have hCount : level + 1 ≤ J := (Nat.le_mul_of_pos_right _ hStar).trans hStage
  have hMul : (directTerminalRowsTime (J - level * jStar) jStar : ℝ) ≤ E :=
    leaf_stage_budget_mono (le_max_right ..) (direct_terminal_rows_time_le hStar hStage)
  have hSummary' : (Tsummary : ℝ) ≤ E :=
    leaf_stage_budget_mono ((le_max_left ..).trans (le_max_left ..)) hSummary
  have hWeight' : (Tweight : ℝ) ≤ E :=
    leaf_stage_budget_mono ((le_max_right ..).trans (le_max_left ..)) hWeight
  have hInstall : ((3 + directRecordDescriptorTableTime J (level + 1) : ℕ) : ℝ) ≤ E :=
    leaf_stage_budget_mono ((by norm_num : (10 : ℝ) ≤ 32).trans (le_max_right ..))
      (direct_record_install_time_le (level := level) hJ hCount)
  have hCopy : (11 : ℝ) ≤ E :=
    leaf_stage_budget_mono ((by norm_num : (11 : ℝ) ≤ 32).trans (le_max_right ..))
      (leaf_stage_budget_const (K := 11) hJ)
  have hThree : (2 : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  calc
    _ ≤ 8 * E := by
      push_cast at hInstall ⊢
      linarith only [hMul, hSummary', hWeight', hInstall, hCopy, show 0 ≤ E by positivity]
    _ = (2 : ℝ) ^ (3 + K * P) := by
      rw [Real.rpow_add (by positivity : 0 < (2 : ℝ)), hThree]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      change 3 + K * P ≤ (K + 3) * P
      rw [add_mul]
      linarith only [hP]

end DesignPIR.Lib.RTreeTime
