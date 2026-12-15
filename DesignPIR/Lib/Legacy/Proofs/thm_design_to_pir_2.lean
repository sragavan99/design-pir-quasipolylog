import DesignPIR.Lib.Tasks.Scheme
import DesignPIR.Proofs.lem_shift_identity
import DesignPIR.Statements.Tasks
import DesignPIR.Lib.Legacy.Statements.Tasks

namespace DesignPIR.Legacy

theorem thm_design_to_pir_2 : Legacy.Statements.thm_design_to_pir_2 :=
  Lib.Tasks.exists_productScheme lem_shift_identity

end DesignPIR.Legacy
