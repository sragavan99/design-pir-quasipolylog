import DesignPIR.Lib.RTree.Tasks
import DesignPIR.Proofs.lem_tabulated_answer

namespace DesignPIR

theorem lem_child_task : Statements.lem_child_task := by
  exact Lib.RTree.child_task lem_tabulated_answer

end DesignPIR
