import DesignPIR.Statements.Codes
import DesignPIR.Lib.Compilers.Doubling

namespace DesignPIR

theorem lem_doubling_compile : Statements.lem_doubling_compile := by
  intro n P _ hP hpriv
  exact ⟨Lib.Compilers.doubling_independent n P hP hpriv,
    Lib.Compilers.doubling_shared n P hP hpriv⟩

end DesignPIR
