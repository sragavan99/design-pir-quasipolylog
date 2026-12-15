import DesignPIR.Lib.RTreeTime.DirectOccupiedAssembly
import DesignPIR.Lib.RTreeTime.DirectOccupiedWeightTime
import DesignPIR.Lib.RTreeTime.DirectSelectorContinuation
import DesignPIR.Lib.RTreeTime.DirectSelectorFullStageTime

/-! Instantiate occupied TREE callbacks with the exact native selector. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit TreeBuild TreeMain TreeServers

set_option autoImplicit false

/-- Instantiate the summary and weight assembly with the native provider. -/
theorem direct_occupied_programs_native (hcounts : Statements.lem_depir_counts)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    DirectOccupiedProgramsFor ht hε := by
  let depth := Nat.clog 2 (t + 1)
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  let C := directSelectorFullStageTimeCoefficient jStar depth
  let stages (b : Fin (t + 1)) := directConcreteSelectorStages jStar (serverLeafLevel t b)
  let prepTime (n : ℕ) (_ : Fin (t + 1)) := directSelectorFullStagePrepareTime (firstTreeStage n) jStar
  let rowTime (n : ℕ) (_ : Fin (t + 1)) := directConcreteSelectorRowTime n jStar
  let stageTime (n : ℕ) (b : Fin (t + 1)) := directOccupiedWeightStageTime n (firstTreeStage n) jStar
    (serverLeafLevel t b) (prepTime n b) (rowTime n b)
  have hStage : ∀ᶠ n : ℕ in atTop, depth * jStar < firstTreeStage n :=
    DepirT.tendsto_firstTreeStage.eventually (eventually_ge_atTop (depth * jStar + 1))
  have hTimes {n : ℕ} (hn : depth * jStar < firstTreeStage n) (b : Fin (t + 1)) :
      ∀ d < depth, (directSelectorStageTime n (firstTreeStage n) jStar (prepTime n b) (rowTime n b) d : ℝ) ≤
        (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * d + 3)) :=
    direct_selector_full_stage_time_le hcounts hStar hn (fun d _ => (direct_concrete_selector_row_time n jStar d).le)
  apply direct_occupied_programs_of_selector hcounts ht hε stages prepTime rowTime stageTime
    (Cprovider := C) (Cweight := directOccupiedWeightTimeCoefficient jStar depth C)
  · exact hStage.mono fun n hn b => hTimes hn b _ (server_leaf_level_lt_clog ht b)
  · refine hStage.mono fun n hn b => ?_
    have hLevel := server_leaf_level_lt_clog ht b
    exact direct_occupied_weight_time_of_selector_le hcounts hStar hn hLevel
      (fun d hd => hTimes hn b d (hd.trans_lt hLevel))
  · exact Eventually.of_forall fun n b _ hd => direct_occupied_weight_stage_time_le hd
  · exact fun b k _ i => direct_concrete_selector_prepare_preserves_global jStar (serverLeafLevel t b) k i
  · exact fun b => direct_concrete_selector_preserves_record jStar (serverLeafLevel t b) (serverLeafLevel t b)
  · exact Eventually.of_forall fun _ hn hTree _ _ _ _ hAddress hAdm _ mem hScalars =>
      hAdm.concrete_selector_continuation hn ht hStar hTree hAddress
        Legacy.lem_tower Legacy.prop_truncation mem hScalars

end DesignPIR.Lib.RTreeTime
