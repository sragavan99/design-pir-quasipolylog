import DesignPIR.Lib.RTreeTime.DirectSelectorStagePrepare
import DesignPIR.Lib.RTreeTime.DirectSelectorStageTime

/-! Bound the native selector with the exact full successor setup time. -/

namespace DesignPIR.Lib.RTreeTime

open TreeBuild TreeServers

set_option autoImplicit false

/-- The full setup's largest fixed overhead is 142 steps at the root. -/
theorem direct_selector_full_stage_prep_time_le (J jStar d : ℕ) :
    directSelectorFullStagePrepareTime J jStar d ≤ 2 * canonicalSelectorChildPrepareTime J jStar d + 142 := by
  have hPrelude := direct_selector_stage_prelude_term_time_le J jStar d
  cases d <;>
    simp only [directSelectorFullStagePrepareTime, directSelectorFactorLiftPrepareTime,
      directSelectorFactorSharedPrepareTime] <;> omega

noncomputable def directSelectorFullStageTimeCoefficient (jStar maxDepth : ℕ) : ℝ :=
  directSelectorStageTimeCoefficient jStar maxDepth
    (directSelectorStagePrepTimeCoefficient jStar maxDepth 142)
    (directStageFactorTimeCoefficient jStar maxDepth 30)

/-- A uniform bound on the provider at each depth, using its actual setup and
factor row time. -/
theorem direct_selector_full_stage_time_le (hcounts : Legacy.Statements.lem_depir_counts)
    {n jStar maxDepth : ℕ} {rowTime : ℕ → ℕ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < firstTreeStage n)
    (hRow : ∀ d, d + 1 < maxDepth →
      let J := firstTreeStage n
      let j := J - d * jStar
      rowTime d ≤ directStageFactorRowTime j jStar d (targetLength J jStar (d + 1))
        (directFinalSummaryGeneratorTime j jStar d)
        (directSelectorStageTime n J jStar (directSelectorFullStagePrepareTime J jStar) rowTime d)) :
    ∀ level < maxDepth,
      (directSelectorStageTime n (firstTreeStage n) jStar (directSelectorFullStagePrepareTime (firstTreeStage n) jStar)
        rowTime level : ℝ) ≤
        (2 : ℝ) ^ (directSelectorFullStageTimeCoefficient jStar maxDepth * (firstTreeStage n : ℝ) ^ (2 * level + 3)) := by
  exact direct_selector_native_stage_time_le hcounts (extra := 142) hStar hStage
    (fun d _ => direct_selector_full_stage_prep_time_le _ _ d) hRow

end DesignPIR.Lib.RTreeTime
