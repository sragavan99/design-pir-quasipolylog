import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.CodeMatrix

namespace DesignPIR

theorem lem_code_matrix : Statements.lem_code_matrix := by
  intro h D _ hD hDh
  obtain ⟨A, hA⟩ := Lib.RowPoly.exists_code_matrix_min_distance h D hD (by omega)
  exact ⟨A, fun b hb => by
    have := hA b hb
    simpa [hammingWeight, Lib.RowPoly.hammingWeight, hammingNorm] using this⟩

end DesignPIR
