import DesignPIR.Statements.TPrivate
import DesignPIR.Lib.Stages.LevelValidity
import DesignPIR.Lib.Stages.LevelCounts

/-! Proof of `lem:stage-level-data`. -/

namespace DesignPIR

open Lib.Stages

theorem lem_stage_level_data : Statements.lem_stage_level_data := by
  intro _ t _ ht r _ _ G hG _
  have hr : 1 ≤ r := Nat.clog_pos one_lt_two (by omega)
  exact ⟨stage_level_data_valid hr G hG, stage_level_count_le G⟩

end DesignPIR
