import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerSplit.Counts

namespace DesignPIR

theorem lem_admissible_counts : Statements.lem_admissible_counts := by
  intro V I _ _ _ _ flag ν ρ h j _
  exact Lib.FinerSplit.outsideCount_le_admissibleCountBound flag ν ρ h j

end DesignPIR
