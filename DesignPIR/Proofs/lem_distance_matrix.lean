import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerRows.DistanceMatrix

/-! Proof of `lem:distance-matrix`. -/

namespace DesignPIR

theorem lem_distance_matrix : Statements.lem_distance_matrix := by
  intro h D hh _ hDh
  exact Lib.FinerRows.exists_distance_matrix h D (by omega)

end DesignPIR
