import DesignPIR.Lib.TruncStages.StageExpansion
import DesignPIR.Proofs.cor_lagrange_tower
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Proofs.lem_lowering_interp
import DesignPIR.Proofs.lem_tower

namespace DesignPIR

theorem lem_stage_expansion : Statements.lem_stage_expansion :=
  Lib.TruncStages.stage_expansion lem_tower lem_boolean_cube lem_lowering_interp cor_lagrange_tower.1

end DesignPIR
