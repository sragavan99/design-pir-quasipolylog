import DesignPIR.Lib.TruncStages.StageExpansion
import DesignPIR.Lib.Legacy.Proofs.cor_lagrange_tower
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Lib.Legacy.Proofs.lem_lowering_interp
import DesignPIR.Lib.Legacy.Proofs.lem_tower

namespace DesignPIR.Legacy

theorem lem_stage_expansion : Legacy.Statements.lem_stage_expansion :=
  Lib.TruncStages.stage_expansion Legacy.lem_tower lem_boolean_cube Legacy.lem_lowering_interp Legacy.cor_lagrange_tower.1

end DesignPIR.Legacy
