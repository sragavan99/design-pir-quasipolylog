import DesignPIR.Lib.RTreeTime.DirectOccupiedSummary

/-! Bound the exact occupied summary time, including publication of the summary pointer. -/

namespace DesignPIR.Lib.RTreeTime

open Filter Finset TreeBuild TreeServers

set_option autoImplicit false

/-- Eventual stage growth accommodates the fixed lookup depth at every leaf. -/
theorem eventually_direct_occupied_summary_lookup {t jStar : ℕ} (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤
        firstTreeStage n - serverLeafLevel t b * jStar - jStar := by
  let depth := Nat.clog 2 (t + 1)
  let lookup := ∑ b : Fin (t + 1), leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b)
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually (eventually_ge_atTop (depth * jStar + lookup))]
    with n hn b
  have hLookup : leafTerminalSummaryLookupDepth jStar (serverLeafLevel t b) ≤ lookup :=
    single_le_sum (f := fun k : Fin (t + 1) => leafTerminalSummaryLookupDepth jStar (serverLeafLevel t k))
      (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hLevel : (serverLeafLevel t b + 1) * jStar ≤ depth * jStar :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (server_leaf_level_lt_clog ht b))
  rw [Nat.succ_mul] at hLevel
  change depth * jStar + lookup ≤ firstTreeStage n at hn
  omega

noncomputable def directOccupiedSummaryTimeCoefficient (jStar maxDepth : ℕ) (Cprovider : ℝ) : ℝ :=
  max (directFinalSummaryProgramTimeCoefficient jStar maxDepth Cprovider) 0 + 1

/-- The summary program and its final pointer copy fit a common stage-power budget. -/
theorem direct_occupied_summary_time_of_selector_le (hcounts : Statements.lem_depir_counts)
    {n J jStar level maxDepth : ℕ} {prepTime rowTime : ℕ → ℕ} {Cprovider : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hLevel : level < maxDepth)
    (hLookup : leafTerminalSummaryLookupDepth jStar level ≤ J - level * jStar - jStar)
    (hNative : (directSelectorStageTime n J jStar prepTime rowTime level : ℝ) ≤
      (2 : ℝ) ^ (Cprovider * (J : ℝ) ^ (2 * level + 3))) :
    (directOccupiedSummaryTime n J jStar level prepTime rowTime : ℝ) ≤
      (2 : ℝ) ^ (directOccupiedSummaryTimeCoefficient jStar maxDepth Cprovider * (J : ℝ) ^ (2 * level + 3)) := by
  have hCore := direct_final_summary_program_time_of_selector_le hcounts hStar hStage hLevel hLookup hNative
  have hJ : 1 ≤ J := by omega
  have hCopy : (1 : ℝ) ≤ (2 : ℝ) ^ (0 * (J : ℝ) ^ (2 * level + 3)) := by simp
  simpa only [directOccupiedSummaryTime, directOccupiedSummaryTimeCoefficient, Nat.cast_one] using
    direct_final_summary_time_le hJ hCore hCopy

end DesignPIR.Lib.RTreeTime
