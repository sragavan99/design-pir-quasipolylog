import DesignPIR.Statements.Codes
import DesignPIR.Lib.Legacy.Statements.Codes
import DesignPIR.Lib.Compilers.Cyclic

namespace DesignPIR.Legacy

theorem lem_cyclic_compile : Legacy.Statements.lem_cyclic_compile := by
  intro n P _ hP hpriv hrec
  exact Lib.Compilers.cyclic_compile n P hP hpriv hrec

end DesignPIR.Legacy
