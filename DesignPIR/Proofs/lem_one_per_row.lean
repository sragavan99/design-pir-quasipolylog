import DesignPIR.Statements.MainMore
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Lib.Barrier.Rows

/-! Proof of the single-row substitution identity. -/

namespace DesignPIR

open Lib.Barrier

theorem lem_one_per_row : Statements.lem_one_per_row := by
  intro X _ _ D R hR H hH hrows hone i₀
  exact one_per_row_of_expansion R hR H hH hrows hone i₀ (lem_boolean_cube.2.2 X H).1

end DesignPIR
