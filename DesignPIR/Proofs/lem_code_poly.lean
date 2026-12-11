import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.CodePolynomial

namespace DesignPIR

theorem lem_code_poly : Statements.lem_code_poly := by
  intro h D ℓ hh _ _ A hA
  exact Lib.RowPoly.exists_row_poly_of_code_matrix hh A (by
    intro b hb
    have := hA b hb
    simpa [hammingWeight, Lib.RowPoly.hammingWeight, hammingNorm] using this)

end DesignPIR
