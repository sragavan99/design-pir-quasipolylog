import DesignPIR.Statements.Main
import DesignPIR.Lib.Rotation.LiftQueries

/-! Proof of `lem:rotation`. -/

namespace DesignPIR

open Lib.Rotation

theorem lem_rotation : Statements.lem_rotation := by
  intro m F k hF hcap
  refine ⟨rot_lift_le hF hcap, ?_⟩
  intro F' _ hquery
  exact card_rotClasses_le_of_insert hquery

end DesignPIR
