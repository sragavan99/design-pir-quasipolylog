import DesignPIR.Lib.TruncStages.TwoChildren
import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.lem_interp_functional

namespace DesignPIR

theorem lem_two_children : Statements.lem_two_children :=
  Lib.TruncStages.two_children lem_tower lem_interp_functional

end DesignPIR
