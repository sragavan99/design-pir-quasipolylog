import DesignPIR.Lib.RTree.Tasks
import DesignPIR.Proofs.lem_tabulated_answer

namespace DesignPIR

theorem lem_leaf_table : Statements.lem_leaf_table := by
  exact Lib.RTree.leaf_table lem_tabulated_answer

end DesignPIR
