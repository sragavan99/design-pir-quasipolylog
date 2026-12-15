import DesignPIR.Lib.TruncStages.TwoChildren
import DesignPIR.Lib.Legacy.Proofs.lem_tower
import DesignPIR.Proofs.lem_interp_functional

namespace DesignPIR.Legacy

theorem lem_two_children : Legacy.Statements.lem_two_children :=
  Lib.TruncStages.two_children Legacy.lem_tower lem_interp_functional

end DesignPIR.Legacy
