import DesignPIR.Lib.RTrunc.TwoChildren
import DesignPIR.Proofs.lem_interp_functional
import DesignPIR.Proofs.lem_tower

namespace DesignPIR

theorem lem_two_children : Statements.lem_two_children :=
  Lib.RTrunc.two_children lem_tower lem_interp_functional

end DesignPIR
