import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerRows.AdaptiveTree

/-! Proof of `lem:adaptive-tree`. -/

namespace DesignPIR

theorem lem_adaptive_tree : Statements.lem_adaptive_tree := by
  intro h D ℓ₀ B hh _ hB
  exact Lib.FinerRows.exists_adaptive_tree_polynomial (by omega) B hB

end DesignPIR
