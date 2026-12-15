import DesignPIR.Lib.RTrunc.Truncation
import DesignPIR.Proofs.lem_stage_expansion
import DesignPIR.Proofs.lem_two_children

namespace DesignPIR

theorem prop_truncation : Statements.prop_truncation :=
  Lib.RTrunc.truncation lem_stage_expansion lem_two_children

end DesignPIR
