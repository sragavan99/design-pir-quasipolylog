import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.WordPolynomials

namespace DesignPIR

theorem prop_table_to_row : Statements.prop_table_to_row := by
  intro h D m ℓ hh hD hm W hW hM
  obtain ⟨-, -, -, h1, h2, h3⟩ := hW
  exact Lib.RowPoly.exists_rowPoly_of_wordFamily hh hD hm W ⟨h1, h2, h3⟩
    (fun d hd hdh hdD => hM d hd (le_min (by omega) hdD))

end DesignPIR
