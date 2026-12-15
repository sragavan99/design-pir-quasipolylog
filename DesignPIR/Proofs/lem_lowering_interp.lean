import DesignPIR.Lib.RTrunc.Lowering
import DesignPIR.Proofs.lem_gap_one
import DesignPIR.Proofs.lem_tower

namespace DesignPIR

theorem lem_lowering_interp : Statements.lem_lowering_interp :=
  Lib.RTrunc.lowering_interp lem_gap_one lem_tower

end DesignPIR
