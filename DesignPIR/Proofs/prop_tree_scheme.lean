import DesignPIR.Statements.TPrivate
import DesignPIR.Lib.TreeScheme.Subtree
import DesignPIR.Proofs.prop_fork
import DesignPIR.Proofs.thm_design_to_pir_2

namespace DesignPIR

theorem prop_tree_scheme : Statements.prop_tree_scheme :=
  Lib.TreeScheme.tree_scheme thm_design_to_pir_2 prop_fork

end DesignPIR
