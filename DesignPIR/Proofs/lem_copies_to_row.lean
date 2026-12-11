import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerRows.CopiesToRow
import DesignPIR.Proofs.lem_boolean_cube

/-! Proof of `lem:copies-to-row`. -/

namespace DesignPIR

theorem lem_copies_to_row : Statements.lem_copies_to_row := by
  intro h D ℓ F _ _ _ hF hrobust
  exact Lib.FinerRows.copy_substitution_is_row_poly
    (fun g c => (lem_boolean_cube.2.1 (Fin ℓ × Fin D) F2 g).2.1 c) hF hrobust

end DesignPIR
