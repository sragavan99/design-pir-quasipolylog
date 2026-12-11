import DesignPIR.Lib.Tasks.Scheme
import DesignPIR.Proofs.lem_shift_identity
import DesignPIR.Statements.Tasks

namespace DesignPIR

theorem thm_design_to_pir_2 : Statements.thm_design_to_pir_2 :=
  Lib.Tasks.exists_productScheme lem_shift_identity

end DesignPIR
