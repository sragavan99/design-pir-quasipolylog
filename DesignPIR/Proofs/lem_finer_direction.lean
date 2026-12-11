import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerSplit.Direction

namespace DesignPIR

theorem lem_finer_direction : Statements.lem_finer_direction := by
  intro V I _ _ _ _ flag p σ hp
  exact Lib.FinerSplit.exists_direction_detectionCount_le flag σ hp

end DesignPIR
